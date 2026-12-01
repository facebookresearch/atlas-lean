# Sparse deconvolution of pulsatile cortisol

Sparse deconvolution recovers the times and sizes of the secretory events behind a sampled cortisol series by fitting a two-compartment model driven by impulses, under the constraint that only a few impulses occur. The estimation is a sparsity-constrained least-squares problem, relaxed by a power-norm penalty and approached using coordinate descent.

**Definition.** Let $x_1$ and $x_2$ be the cortisol concentrations in the adrenal glands and in serum, $\theta_1$ the infusion rate from the glands into the blood and $\theta_2$ the clearance rate, restricted on this page to $\theta_1>\theta_2\ge0$ (see Expansion), and let the input be impulses at integer minutes,

$$\frac{dx_1}{dt}=-\theta_1x_1+u(t),\qquad \frac{dx_2}{dt}=\theta_1x_1-\theta_2x_2,\qquad u(t)=\sum_{i=1}^{N}q_i\,\delta(t-\tau_i),\qquad x_1(0)=0,$$

with $q_i\ge0$ the amount released at minute $\tau_i=i$ (zero if no pulse occurs then) and $N=1440$ over $24$ hours. With $M$ samples $y_{t_k}=x_2(t_k)+v_{t_k}$, Gaussian measurement errors $v$ and initial serum level $y_0$, solving the linear equations gives

$$\mathbf y=A_\theta\,y_0+B_\theta\,\mathbf u+\mathbf v,\qquad a_{t_k}=e^{-\theta_2k},$$

for the sample $t_k$ at minute $k$, where the rows of $B_\theta$ sample the response of $x_2$ to unit impulses, built from $\frac{\theta_1}{\theta_1-\theta_2}\bigl(e^{-\theta_2s}-e^{-\theta_1s}\bigr)$, and $\mathbf u=(q_1,\dots,q_N)$. Causality gives $B_{ki}=0$ for $t_k<\tau_i$; otherwise its entry is the displayed kernel at $s=t_k-\tau_i$. The *deconvolution problem* is

$$\inf_{\theta,\mathbf u}\ \|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2\quad\text{subject to}\quad 15\le\|\mathbf u\|_0\le22,\ \ \mathbf u\ge0,\ \ 4\theta_2\le\theta_1,\ \ \theta_1>\theta_2\ge0,$$

with $\|\mathbf u\|_0$ the number of nonzero entries; attainment of this infimum is not asserted. Its relaxation uses a positive regularization parameter $\lambda>0$ (a page restriction) and seeks minimizers of

$$J_\lambda(\theta,\mathbf u)=\tfrac12\|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2+\lambda\,\|\mathbf u\|_p^p,\qquad 0<p\le2,$$

over $\mathbf u\ge0$ and the same constraints on $\theta$. The ideal coordinate-minimization steps are $\mathbf u^{(l+1)}\in\arg\min_{\mathbf u\ge0}J_\lambda(\theta^{(l)},\mathbf u)$ and $\theta^{(l+1)}\in\arg\min_\theta J_\lambda(\theta,\mathbf u^{(l+1)})$, with the latter minimization over feasible $\theta$. Each step chooses a minimizer when one exists; no update is defined if its minimizer set is empty. The source uses a re-weighted-norm (FOCUSS-type) method for the first step, with at most a prescribed number of nonzeros; no guarantee that this numerical procedure attains a global minimizer is asserted here. The parameter $\lambda$ is chosen so that the number of nonzero entries of $\mathbf u$ lies between $15$ and $22$, then tuned by generalized cross-validation.

## Context

The bounds $15$–$22$ on the number of secretory events per day and $4\theta_2\le\theta_1$ come from earlier physiological estimates; the sparse problem is in general NP-hard, which motivates the relaxation. The source applies the method to cortisol series from ten women and to simulated series, and its accuracy findings are empirical. The method does not assume the Gaussian pulse shape of the [convolution model of pulsatile hormone secretion](convolution-model-of-pulsatile-hormone-secretion.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

This page defines a model and an estimation method; it states no theorem, and the source gives no convergence proof for the coordinate descent. The source's constraints, written as $C\theta\le b$, are $4\theta_2\le\theta_1$ and $\theta\ge0$; they admit $\theta_1=\theta_2=0$, where the impulse response $\frac{\theta_1}{\theta_1-\theta_2}(e^{-\theta_2s}-e^{-\theta_1s})$ is undefined. This page restricts the feasible set to $\theta_1>\theta_2\ge0$, on which the response is defined, and does not treat the degenerate point. The feasible set of $\theta$ is not closed. Attainment and uniqueness of its coordinate-step minimizers are not asserted, nor is an update at every step or convergence of the iteration.

## Sources

- R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown, "Deconvolution of Serum Cortisol Levels by Using Compressed Sensing", *PLoS ONE* 9(1) (2014) e85204, <https://doi.org/10.1371/journal.pone.0085204>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3904842/>: Methods, "Model formulation", Equations (1)–(5) and the definitions of $a_{t_k}$, $b_{t_k}$, $A_\theta$, $B_\theta$; "Estimation", the constraints, problem (6), the relaxation (7), the coordinate-descent steps (8)–(9), the FOCUSS variant and the choice of $\lambda$; the equations are typeset images in the article and were read in those images.
