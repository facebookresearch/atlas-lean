# Tewari-Bartlett characterization of consistent multiclass surrogates

A multiclass surrogate is consistent exactly when its achievable conditional loss set satisfies a geometric calibration condition, which the Lee–Lin–Wahba loss passes and the Weston–Watkins and Crammer–Singer losses fail.

**Theorem (Tewari–Bartlett).** Let $Y\in\{1,\dots,K\}$ and let $\Psi:\mathbb R^m\to\mathbb R_+^K$ map a score vector to the vector of surrogate losses $(\Psi_1(t),\dots,\Psi_K(t))$, one per true class, together with a fixed prediction map $\operatorname{pred}:\mathbb R^m\to\{1,\dots,K\}$ (ties broken by a fixed rule). Let $\mathcal R=\{\Psi(t):t\in\mathbb R^m\}$ and $\mathcal S=\overline{\operatorname{conv}}(\mathcal R)$. Call $\Psi$ classification calibrated if for every probability vector $p\in\Delta_K$ and every $j$ with $p_j<\max_kp_k$,

$$
\inf\{\langle p,z\rangle:z\in\mathcal S,\ z\text{ a limit of }\Psi(t_n)\text{ with }\operatorname{pred}(t_n)=j\}>\inf_{z\in\mathcal S}\langle p,z\rangle.
$$

Then $\Psi$ is classification calibrated iff, for every distribution of $(X,Y)$ and every sequence of score functions $f_n$, $\mathbb E\,\langle p(X),\Psi(f_n(X))\rangle\to\inf_f\mathbb E\,\langle p(X),\Psi(f(X))\rangle$ implies $L(\operatorname{pred}\circ f_n)\to L^*$. The condition only concerns strictly suboptimal labels: at a posterior with several maximal classes (for example the uniform posterior) it imposes nothing among the tied classes. As applications, the Lee–Lin–Wahba multicategory hinge loss is calibrated, while for the Weston–Watkins and Crammer–Singer losses the source exhibits posteriors with no class probability above $1/2$ at which surrogate-optimal scores can predict a strictly suboptimal class, so these losses are not calibrated.

## Expansion

Define the achievable-loss set and the calibration condition through supporting hyperplanes of $\mathcal S$. Prove that calibration implies a uniform gap function $\delta(\varepsilon)>0$ by compactness of $\Delta_K$, and integrate it to transfer surrogate consistency to 0–1 consistency. For the converse, construct a point-mass distribution at a posterior where the condition fails. For each multiclass SVM loss, locate the minimizers of $\langle p,z\rangle$ on $\mathcal S$ at the source's specific posteriors.

## Depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Proof depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Sources

- A. Tewari and P. L. Bartlett, *On the consistency of multiclass classification methods*, Journal of Machine Learning Research 8 (2007), main characterization theorem and applications. [https://jmlr.org/papers/v8/tewari07a.html](https://jmlr.org/papers/v8/tewari07a.html)
- T. Zhang, *Statistical analysis of some multi-category large margin classification methods*, Journal of Machine Learning Research 5 (2004), consistency analysis of multiclass large-margin losses. [https://jmlr.org/papers/v5/zhang04b.html](https://jmlr.org/papers/v5/zhang04b.html)
