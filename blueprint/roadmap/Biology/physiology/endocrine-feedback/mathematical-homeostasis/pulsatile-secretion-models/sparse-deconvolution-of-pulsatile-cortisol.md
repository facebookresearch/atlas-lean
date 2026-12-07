# Sparse deconvolution of pulsatile cortisol

Sparse deconvolution recovers the times and sizes of the secretory events behind a sampled cortisol series by fitting a two-compartment model driven by impulses, under the constraint that only a few impulses occur. The estimation is a sparsity-constrained least-squares problem, relaxed by a power-norm penalty and approached using coordinate descent.

**Definition.** Let $\mathbf u=(q_1,\dots,q_N)\ge0$, with $N=1440$, be the vector of minute-grid input amounts over $24$ hours. Let $y_{t_k}$ be the measured serum cortisol concentration at minute $k\in\{10,20,\dots,10M\}$, with $M=144$, let $y_0$ be the initial serum level, and let $\mathbf v$ be Gaussian measurement noise. Write $\theta_1$ for the infusion rate from the adrenal glands into serum and $\theta_2$ for the clearance rate, restricted here to $\theta_1>\theta_2\ge0$ (see Expansion). The source's discrete input-output model is

$$\mathbf y=A_\theta\,y_0+B_\theta\,\mathbf u+\mathbf v,\qquad a_{t_k}=e^{-\theta_2k},$$

where the row of $B_\theta$ for the measurement at minute $k$ is

$$b_{t_k}=\bigl(\kappa(k),\ \kappa(k-1),\ \dots,\ \kappa(1),\ \underbrace{0,\dots,0}_{N-k}\bigr),\qquad \kappa(s)=\frac{\theta_1}{\theta_1-\theta_2}\bigl(e^{-\theta_2s}-e^{-\theta_1s}\bigr).$$

The *deconvolution problem* is

$$\inf_{\theta,\mathbf u}\ \|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2\quad\text{subject to}\quad 15\le\|\mathbf u\|_0\le22,\ \ \mathbf u\ge0,\ \ 4\theta_2\le\theta_1,\ \ \theta_1>\theta_2\ge0,$$

with $\|\mathbf u\|_0$ the number of nonzero entries; attainment of this infimum is not asserted. Its relaxation uses a regularization parameter $\lambda>0$ and seeks minimizers of

$$J_\lambda(\theta,\mathbf u)=\tfrac12\|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2+\lambda\,\|\mathbf u\|_p^p,\qquad 0<p\le2,$$

over $\mathbf u\ge0$ and the same constraints on $\theta$. The ideal coordinate-minimization steps are $\mathbf u^{(l+1)}\in\arg\min_{\mathbf u\ge0}J_\lambda(\theta^{(l)},\mathbf u)$ and $\theta^{(l+1)}\in\arg\min_\theta J_\lambda(\theta,\mathbf u^{(l+1)})$, with the latter minimization over feasible $\theta$. The source carries out the first step by a re-weighted-norm (FOCUSS-type) method with at most a prescribed number of nonzeros; that this procedure attains a global minimizer is not asserted. The parameter $\lambda$ is chosen so that the number of nonzero entries of $\mathbf u$ lies between $15$ and $22$, then tuned by generalized cross-validation.

## Context

The source obtains the discrete model from its two-compartment model, Eqs. (1)–(2), with initial adrenal concentration $x_1(0)=0$ and impulses at integer minutes. This page states its discrete estimation problem rather than a continuous-to-discrete equivalence.

The bounds $15$–$22$ on the number of secretory events per day and $4\theta_2\le\theta_1$ come from earlier physiological estimates; the sparse problem is in general NP-hard, which motivates the relaxation. The source applies the method to cortisol series from ten women and to simulated series, and its accuracy findings are empirical. The method does not assume the Gaussian pulse shape of the [convolution model of pulsatile hormone secretion](convolution-model-of-pulsatile-hormone-secretion.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

This page defines a model and an estimation method; it states no theorem, and the source gives no convergence proof for the coordinate descent. The source's constraints, written as $C\theta\le b$, are $4\theta_2\le\theta_1$ and $\theta\ge0$; they admit $\theta_1=\theta_2=0$, where the impulse response $\frac{\theta_1}{\theta_1-\theta_2}(e^{-\theta_2s}-e^{-\theta_1s})$ is undefined. This page restricts the feasible set to $\theta_1>\theta_2\ge0$, on which the response is defined, and does not treat the degenerate point. The existence and uniqueness of the coordinate-step minimizers and the convergence of the iteration are not asserted.

## Sources

- R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown, "Deconvolution of Serum Cortisol Levels by Using Compressed Sensing", *PLoS ONE* 9(1) (2014) e85204, <https://doi.org/10.1371/journal.pone.0085204>; open-access published version: Methods, "Model formulation", Equations (1)–(5) and the definitions of $a_{t_k}$, $b_{t_k}$, $A_\theta$, $B_\theta$; "Estimation", the constraints, problem (6), the relaxation (7), the coordinate-descent steps (8)–(9), the FOCUSS variant and the choice of $\lambda$.
