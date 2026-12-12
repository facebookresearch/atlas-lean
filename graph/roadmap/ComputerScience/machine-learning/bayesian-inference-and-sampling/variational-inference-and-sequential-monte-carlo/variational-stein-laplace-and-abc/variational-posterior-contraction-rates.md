# Zhang-Gao theorem: contraction rates of variational posteriors

A variational approximation to a posterior that contracts at rate eps_n contracts at rate eps_n plus the variational approximation gap, measured as the best attainable Kullback-Leibler divergence per observation.

**Theorem (Zhang–Gao).** Let $X^{(n)}\sim P_0^{(n)}$, let $\{P_\theta^{(n)}:\theta\in\Theta\}$ be a model with prior $\Pi$, let $L(\cdot,\cdot)\ge0$ be a loss, and let $\hat Q$ be the variational posterior $\arg\min_{Q\in\mathcal{S}}D(Q\|\Pi(\cdot\mid X^{(n)}))$ over a family $\mathcal{S}$. Let $\varepsilon_n$ satisfy $n\varepsilon_n^2\ge1$, and let $C,C_1,C_2,C_3>0$ with $C>C_2+C_3+2$. Assume that for every $\varepsilon>\varepsilon_n$ there are sets $\Theta_n(\varepsilon)\subseteq\Theta$ and tests $\phi_n$ such that

$$
P_0^{(n)}\phi_n+\sup_{\theta\in\Theta_n(\varepsilon):\,L(P_\theta^{(n)},P_0^{(n)})\ge C_1n\varepsilon^2}P_\theta^{(n)}(1-\phi_n)\le e^{-Cn\varepsilon^2},\tag{C1}
$$

$$
\Pi(\Theta_n(\varepsilon)^c)\le e^{-Cn\varepsilon^2},\tag{C2}
$$

and that, for some $\rho>1$,

$$
\Pi\bigl(D_\rho(P_0^{(n)}\|P_\theta^{(n)})\le C_3n\varepsilon_n^2\bigr)\ge e^{-C_2n\varepsilon_n^2},\tag{C3}
$$

where $D_\rho$ is the Rényi divergence of order $\rho$. Then

$$
P_0^{(n)}\hat Q\,L(P_\theta^{(n)},P_0^{(n)})\le Mn(\varepsilon_n^2+\gamma_n^2),\qquad\gamma_n^2=\frac1n\inf_{Q\in\mathcal{S}}P_0^{(n)}D\bigl(Q\|\Pi(\cdot\mid X^{(n)})\bigr),
$$

for a constant $M$ depending only on $C_1$, $C$ and $\rho$.

Tests and sieves at every scale $\varepsilon>\varepsilon_n$ are what control the posterior expectation of an unbounded loss: a single-scale test can be passed while a vanishing posterior probability carries an exponentially large loss.

## Expansion

Use the Donsker–Varadhan variational inequality $Qf\le D(Q\|\Pi(\cdot\mid X))+\log\Pi(e^f\mid X)$ with $f$ a multiple of the loss. Bound $P_0\log\Pi(e^{tL}\mid X)$ by $O(n\varepsilon_n^2)$ using the tests, the sieve and the prior mass condition, as in the proof of posterior contraction but in exponential-moment form. Combine with the definition of $\hat Q$ to replace $D(\hat Q\|\Pi(\cdot\mid X))$ by $n\gamma_n^2$.

## Depends on

- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)

## Proof depends on

- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)
- [Donsker–Varadhan variational formula](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- F. Zhang and C. Gao, *Convergence rates of variational posterior distributions*, Annals of Statistics 48(4) (2020), 2180–2207, <https://doi.org/10.1214/19-AOS1883>.
