# Sparse deconvolution of pulsatile cortisol

Sparse deconvolution recovers the times and
sizes of the secretory events behind a sampled cortisol series by fitting a two-compartment model
driven by impulses, under the constraint that only a few impulses occur. The estimation is a
sparsity-constrained least-squares problem, relaxed by a power-norm penalty and approached using
coordinate descent.

**Definition.** Let $\mathbf u=(q_1,\dots,q_N)\ge0$, with $N=1440$, be the vector of minute-grid
input amounts over $24$ hours. Let $y_{t_k}$ be the measured serum cortisol concentration at minute
$k\in\{10,20,\dots,10M\}$, with $M=144$, let $y_0$ be the initial serum level, and let $\mathbf v$
be Gaussian measurement noise. Write $\theta_1$ for the infusion rate from the adrenal glands into
serum and $\theta_2$ for the clearance rate, restricted here to $\theta_1>\theta_2\ge0$. The
source's discrete input-output model is

$$\mathbf y=A_\theta\,y_0+B_\theta\,\mathbf u+\mathbf v,\qquad a_{t_k}=e^{-\theta_2k},$$

where the row of $B_\theta$ for the measurement at minute $k$ is

$$b_{t_k}=\bigl(\kappa(k),\ \kappa(k-1),\ \dots,\ \kappa(1),\
\underbrace{0,\dots,0}_{N-k}\bigr),\qquad
\kappa(s)=\frac{\theta_1}{\theta_1-\theta_2}\bigl(e^{-\theta_2s}-e^{-\theta_1s}\bigr).$$

The *deconvolution problem* is

$$\inf_{\theta,\mathbf u}\ \|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2\quad\text{subject
to}\quad 15\le\|\mathbf u\|_0\le22,\ \ \mathbf u\ge0,\ \ 4\theta_2\le\theta_1,\ \
\theta_1>\theta_2\ge0,$$

with $\|\mathbf u\|_0$ the number of nonzero entries; attainment of this infimum is not asserted.
Its relaxation uses a regularization parameter $\lambda>0$ and seeks minimizers of

$$J_\lambda(\theta,\mathbf u)=\tfrac12\|\mathbf y-A_\theta y_0-B_\theta\mathbf
u\|_2^2+\lambda\,\|\mathbf u\|_p^p,\qquad 0\lt p\le2,$$

over $\mathbf u\ge0$ and the same constraints on $\theta$. The ideal coordinate-minimization steps
are $\mathbf u^{(l+1)}\in\arg\min_{\mathbf u\ge0}J_\lambda(\theta^{(l)},\mathbf u)$ and
$\theta^{(l+1)}\in\arg\min_\theta J_\lambda(\theta,\mathbf u^{(l+1)})$, with the latter minimization
over feasible $\theta$. The source carries out the first step by a re-weighted-norm (FOCUSS-type)
method; only its admissible outputs, nonnegative inputs with at most the prescribed number of
nonzeros, are specified. For a supplied fitted-input path $\lambda\mapsto\mathbf u(\lambda)$, the
selectable weights are the $\lambda>0$ with $\mathbf u(\lambda)\ge0$ and
$15\le\|\mathbf u(\lambda)\|_0\le22$; the generalized cross-validation choices are those at which a
supplied score is least.

## Remarks

The source's claims beyond the statement above.

- Methods, "Model formulation": "we assume that impulses occur at integer minute values." and "we assume that the initial condition of the cortisol level in the adrenal glands is zero".
- Methods, "Estimation": "In modeling cortisol secretion over 24 hours, results from previous studies suggest that there are 15 to 22 secretory events [10], [11], [15], [16], and on average, there are 18 secretory events [12]."; "we follow [10] and assume that the infusion rate of cortisol from the adrenal glands to the circulation is at least four times the clearance rate of cortisol by the liver"; "This optimization problem is generally considered as NP-hard."
- Abstract: "we successfully deconvolve both simulated datasets and actual 24-hr serum cortisol datasets sampled every 10 minutes from 10 healthy women."

## Sources

- R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown, "Deconvolution of Serum Cortisol Levels by Using Compressed Sensing", *PLoS ONE* 9(1) (2014) e85204, <https://doi.org/10.1371/journal.pone.0085204>; open-access published version: Methods, "Model formulation", Equations (1)–(5) and the definitions of $a_{t_k}$, $b_{t_k}$, $A_\theta$, $B_\theta$; "Estimation", the constraints, problem (6), the relaxation (7), the coordinate-descent steps (8)–(9), the FOCUSS variant and the choice of $\lambda$.
