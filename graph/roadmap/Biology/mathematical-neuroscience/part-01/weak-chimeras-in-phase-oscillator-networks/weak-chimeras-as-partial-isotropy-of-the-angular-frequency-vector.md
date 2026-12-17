# Weak chimeras as partial isotropy of the angular frequency vector

**Setting.** Let $\Gamma \subseteq S_n$ act transitively on $\mathbb{C}_\bullet^n = (\mathbb{C}\setminus\{0\})^n$ by permuting coordinates, and let $F:\mathbb{C}_\bullet^n \to \mathbb{C}^n$ be $\Gamma$-equivariant, defining the oscillator system $\dot z_k = z_k F_k(z)$, $k = 1,\dots,n$. Write $C_k(z) = z_k/|z_k|$. The standing assumptions are that (a) the dynamics are well defined on $\mathbb{C}_\bullet^n$, (b) $\omega(z) \subseteq \mathbb{C}_\bullet^n$ for all $z \in \mathbb{C}_\bullet^n$, and (c) the derivative $\frac{d}{dt}C_k(z(t))$ exists for every trajectory $z(t)$. For the curve $\gamma_T$ traced by a solution $z(t)$, $t \in [0,T]$, the change in argument of $z_k$ is $\Delta\arg C_k(\gamma_T) = \int_0^T \operatorname{Im}F_k(z(t))\,dt$, and the asymptotic angular frequency of oscillator $k$ along the trajectory from $z_0$ is

$$\Omega_k(z_0) = \lim_{T\to\infty}\frac{1}{T}\int_0^T \operatorname{Im}F_k(z(t))\,dt,$$

the average change of $\arg z_k$ per unit time; $\Omega(z_0) = (\Omega_1(z_0),\dots,\Omega_n(z_0))$ is the *angular frequency vector*. For phase oscillators $\dot\varphi = Y(\varphi)$ on $\mathbb{T}^n$ (embedded by $z_k = e^{i\varphi_k}$) this is $\Omega_k(\varphi_0) = \lim_{T\to\infty}\hat\varphi_k(T)/T$ for a continuous lift $\hat\varphi$. A point $x$ of a compact differentiable manifold $X$ with a flow $\Phi_t$ is *quasi-regular* if $\lim_{T\to\infty}\frac{1}{T}\int_0^T f(\Phi_t(x))\,dt$ exists for every continuous $f : X \to \mathbb{R}$, and the points that are not quasi-regular have zero measure for every finite measure on $X$ invariant under the flow (the source's Theorem 1, after Schwartzman and Oxtoby). The limits above exist at every quasi-regular initial condition, and angular frequency vectors are evaluated only at quasi-regular initial conditions. Write $\Gamma_{\Omega(z_0)} = \{\gamma \in \Gamma : \gamma\Omega(z_0) = \Omega(z_0)\}$ for the isotropy subgroup.

**Definition.** A compact, connected, chain-recurrent, dynamically invariant set $A \subseteq \mathbb{C}_\bullet^n$ is a *weak chimera* if

$$\{\mathrm{id}\} \subsetneq \Gamma_{\Omega(z_0)} \subsetneq \Gamma\qquad\text{for all } z_0 \in A,$$

the angular frequency vectors being evaluated, as above, at quasi-regular $z_0$. A weak chimera $A$ that supports an SRB measure $\mu$ is called *observable*, and then $\{\mathrm{id}\} \subsetneq \Gamma_{\Omega(A)} \subsetneq \Gamma$, where $\Omega(A) = \int_A \operatorname{Im}F\,d\mu$.

**Properties.**

1. Let $A$ be a compact invariant set with instantaneous symmetry group $T(A)$ and setwise symmetry group $\Sigma(A)$, carrying a unique ergodic invariant measure $\mu$, and write $\Omega(A) = \int_A \operatorname{Im}F\,d\mu$. Then

    $$\{\mathrm{id}\} \subseteq T(A) \subseteq \Sigma(A) \subseteq \Gamma_{\Omega(A)} \subseteq \Gamma,$$

    so any nontrivial symmetry of a solution forces some frequency synchrony.

2. If $A \subseteq \mathbb{T}^n$ is a weak chimera, then so is $\gamma A$ for every $\gamma \in \Gamma$.
3. If $z(t)$ is a solution from a quasi-regular $z_0$ and there are $j \ne \ell$ and $M, R > 0$ such that $\Delta\arg C_\ell(\gamma_T) < M$ and $\Delta\arg C_j(\gamma_T) > RT$ for all $T > 0$, then $\Gamma_{\Omega(z_0)} \subsetneq \Gamma$. Such dynamics are observed for pure amplitude chimeras.

## Remarks

**The source's versions.** The standing assumptions on $F$: (a) (11) generates well-defined dynamics on $\mathbb{C}_\bullet^n$, (b) $\omega(z)\subset\mathbb{C}_\bullet^n$ for every $z\in\mathbb{C}_\bullet^n$, and (c) along every trajectory $z(t)$ the derivative $C_k'(z(t)):=\frac{d}{dt}C_k(z(t))$ exists (Section 3.1). Quasi-regular points: for a flow $\Phi_t:X\to X$, $t\in\mathbb{R}$, on a compact differentiable manifold $X$, Theorem 1 (Schwartzman 1957; Oxtoby 1952) says that the points that fail to be quasi-regular form a set of measure zero for every finite $\Phi_t$-invariant measure on $X$ (Section 2.1). The convention for averages: the limit exists, in particular, for every quasi-regular initial condition $x_0$, and from then on $x_0\in X$ is always taken quasi-regular whenever averages (7) are computed (Section 2.3).

Definition 3: a *weak chimera* for (11) is a compact, connected, chain-recurrent, dynamically invariant set $A\subset\mathbb{C}_\bullet^n$ with $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(\varphi_0)}\subsetneq\Gamma$ for every $\varphi_0\in A$; a weak chimera $A$ carrying an SRB measure is termed *observable*, and then $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(A)}\subsetneq\Gamma$ (Section 3.1).

Proposition 2: if a solution $z(t)$ of (11) has $j\neq\ell$ and $M,R>0$ with $\Delta\arg C_\ell(\gamma_T)<M$ and $\Delta\arg C_j(\gamma_T)>RT$ for every $T$, then $\Gamma_{\Omega(A)}\subsetneq\Gamma$; by its proof, this follows at once from $\Omega_k(z_0)=\lim_{T\to\infty}\frac{1}{T}\Delta\arg C_k(\gamma_T)$. Before it, the source says that such dynamics occur for *pure amplitude chimeras* (Zakharova et al. 2014), so that its definition is general enough to treat such chimeras rigorously, and that systems of the form (11) describe oscillator models of a more general kind, in which *amplitude-mediated chimeras* have been seen (Sethia et al. 2013) (Section 3.1).

Proposition 3: for a weak chimera $A\subset\mathbb{T}^n$ and any $\gamma\in\Gamma$, $\gamma A$ is a weak chimera too, which its proof derives directly from the $\Gamma$-equivariance of $F$ (Section 3.1). The inclusions of property 1 are the source's (15) (Section 3.2). Of their converse, the source says that a solution's symmetries automatically force its angular frequencies to synchronize, and that such symmetries are not needed: it shows that weak chimeras exist for coupled phase oscillators with neither instantaneous nor setwise symmetries (Abstract).

The original definition, for phase oscillators: a compact, connected, chain-recurrent, dynamically invariant set $A\subset\mathbb{T}^n$ is a weak chimera when some three distinct oscillators $j,k,\ell$ satisfy $\Omega_j(\varphi_0)=\Omega_k(\varphi_0)\neq\Omega_\ell(\varphi_0)$ for every $\varphi_0\in A$ (Section 1, after Ashwin and Burylko 2015). The source compares the two: Definition 3 is stricter than Ashwin and Burylko's (2015) original definition, since for $A$ it counts frequency synchronization towards a weak chimera only between oscillators that symmetry relates, whereas the original definition uses the set $\Theta(A)=\{\gamma\in S_n : \gamma\Omega(A)=\Omega(A)\}$, rather than the isotropy subgroup of $\Omega(A)$ in $\Gamma$. Its example is a $\mathbb{Z}_n$-equivariant but not $S_n$-equivariant phase oscillator system, such as a phase-oscillator ring with nonlocal coupling, with a synchronous solution $\varphi_0$, for which $\Theta(\varphi_0)=S_n\supsetneq\mathbb{Z}_n$ (Section 4).

## Expansion

As in the source: the map $\operatorname{Im}F$ is a $\Gamma$-equivariant observable, and $\Omega$ is its time average, so a symmetry of the set carries time averages to time averages and fixes $\Omega$, giving property 1; equivariance of $F$ gives property 2.

Derived here, not stated in the source: property 2 holds for every weak chimera $A \subseteq \mathbb{C}_\bullet^n$, not only for $A \subseteq \mathbb{T}^n$. By equivariance each $\gamma \in \Gamma$ is a homeomorphism commuting with the flow, so it preserves compactness, connectedness, chain recurrence, invariance and quasi-regularity, and $\Omega(\gamma z_0) = \gamma\Omega(z_0)$; hence $\Gamma_{\Omega(\gamma z_0)} = \gamma\,\Gamma_{\Omega(z_0)}\gamma^{-1}$ lies strictly between $\{\mathrm{id}\}$ and $\Gamma$ whenever $\Gamma_{\Omega(z_0)}$ does.

Derived here, not stated in the source: in property 3 the second inequality is read for $T > 0$, since both sides vanish at $T = 0$, and the conclusion is for the angular frequency vector $\Omega(z_0)$ of the given solution, which is what the source's proof computes; there $\Omega_\ell(z_0) \le 0 < R \le \Omega_j(z_0)$, and transitivity gives a $\gamma \in \Gamma$ with $\gamma(j) = \ell$ that does not fix $\Omega(z_0)$.

Derived here, not stated in the source: the full-measure statement of Theorem 1 can fail for an infinite invariant measure on the non-compact $\mathbb{C}_\bullet^n$. For $n = 1$ and $\dot z = z$, the flow $z \mapsto e^t z$ preserves the infinite measure $dr\,d\theta/r$, and for the bounded continuous $f(z) = \sin\big(\log\max(\log|z|, 1)\big)$ the averages $\frac{1}{T}\int_0^T f(e^t z_0)\,dt$ converge for no $z_0$, since $\int_0^T \sin(\log t)\,dt = \frac{T}{2}\big(\sin\log T - \cos\log T\big)$; so no point is quasi-regular.

## Sources

- Bick C, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry", *Journal of Nonlinear Science* 27(2) (2017), 605–626, Abstract, Sections 1, 2.1, 2.3, 3.1, 3.2 and 4, Eqs. (11)–(15), Definitions 2–3, Propositions 2–3 and Theorem 1, <https://doi.org/10.1007/s00332-016-9345-2>, PMCID PMC5367817.
