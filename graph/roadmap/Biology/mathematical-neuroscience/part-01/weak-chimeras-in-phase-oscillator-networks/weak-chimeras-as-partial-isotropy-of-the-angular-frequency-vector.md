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

**The source's versions.** The standing assumptions: "we assume that $F$ is such that (a) the dynamics of (11) are well defined on $\mathbb{C}_\bullet^n$, (b) we have $\omega(z)\subset\mathbb{C}_\bullet^n$ for all $z\in\mathbb{C}_\bullet^n$ and (c) the derivative $C_k'(z(t)):=\frac{d}{dt}C_k(z(t))$ exists for any trajectory $z(t)$" (Section 3.1). Quasi-regular points: "Let $X$ be a compact differentiable manifold with a flow $\Phi_t:X\to X$, $t\in\mathbb{R}$", and Theorem 1 (Schwartzman 1957; Oxtoby 1952): "The set of points which are not quasi-regular has zero measure with respect to every finite measure on $X$ that is invariant under the flow $\Phi_t$." (Section 2.1). The convention for averages: "The limit exists in particular for every quasi-regular initial condition $x_0$, and henceforth, we will always assume that $x_0\in X$ is quasi-regular when averages (7) are evaluated." (Section 2.3).

Definition 3: "A compact, connected, chain-recurrent and dynamically invariant set $A\subset\mathbb{C}_\bullet^n$ is a *weak chimera* for (11) if $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(\varphi_0)}\subsetneq\Gamma$ for all $\varphi_0\in A$. If a weak chimera $A$ supports an SRB measure, then it is called *observable* and we have $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(A)}\subsetneq\Gamma$." (Section 3.1).

Proposition 2: "Suppose that $z(t)$ is a solution of (11) such that there are $j\neq\ell$, $M,R>0$ such that $\Delta\arg C_\ell(\gamma_T)<M$ and $\Delta\arg C_j(\gamma_T)>RT$ for all $T$. Then, $\Gamma_{\Omega(A)}\subsetneq\Gamma$." Its proof: "Immediate from $\Omega_k(z_0)=\lim_{T\to\infty}\frac{1}{T}\Delta\arg C_k(\gamma_T)$." Before it, the source says that "such dynamics are observed for "pure amplitude chimeras" (Zakharova et al. 2014), and thus, our definition is sufficiently general to provide a rigorous framework for such chimeras", and that systems of the form (11) describe "more general oscillator models where "amplitude-mediated chimeras" have been observed (Sethia et al. 2013)" (Section 3.1).

Proposition 3: "If $A\subset\mathbb{T}^n$ is a weak chimera, so is $\gamma A$ for any $\gamma\in\Gamma$." Its proof: "The assertion follows directly from $\Gamma$-equivariance of $F$." (Section 3.1). The inclusions of property 1 are the source's (15) (Section 3.2). Of their converse, the source says: "Symmetries of solutions automatically imply angular frequency synchronization. We show that the presence of such symmetries is not necessary by giving a result for the existence of weak chimeras without instantaneous or setwise symmetries for coupled phase oscillators." (Abstract).

The original definition, for phase oscillators: "a compact, connected, chain-recurrent, and dynamically invariant set $A\subset\mathbb{T}^n$ is a weak chimera if there are distinct oscillators $j,k,\ell$ such that $\Omega_j(\varphi_0)=\Omega_k(\varphi_0)\neq\Omega_\ell(\varphi_0)$ for all $\varphi_0\in A$" (Section 1, after Ashwin and Burylko 2015). The source compares: "Compared to the original definition of a weak chimera in (Ashwin and Burylko 2015), Definition 3 is more restrictive. More precisely, for $A$, we require that frequency synchronization is only relevant for a weak chimera if the oscillators are related by symmetry. By contrast, the original definition considers the set $\Theta(A)=\{\gamma\in S_n : \gamma\Omega(A)=\Omega(A)\}$", rather than the isotropy subgroup of $\Omega(A)$ in $\Gamma$. Its example is a $\mathbb{Z}_n$-equivariant but not $S_n$-equivariant phase oscillator system, "for example, a nonlocally coupled ring of phase oscillators", with a synchronous solution $\varphi_0$, for which $\Theta(\varphi_0)=S_n\supsetneq\mathbb{Z}_n$ (Section 4).

## Expansion

As in the source: the map $\operatorname{Im}F$ is a $\Gamma$-equivariant observable, and $\Omega$ is its time average, so a symmetry of the set carries time averages to time averages and fixes $\Omega$, giving property 1; equivariance of $F$ gives property 2.

Derived here, not stated in the source: property 2 holds for every weak chimera $A \subseteq \mathbb{C}_\bullet^n$, not only for $A \subseteq \mathbb{T}^n$. By equivariance each $\gamma \in \Gamma$ is a homeomorphism commuting with the flow, so it preserves compactness, connectedness, chain recurrence, invariance and quasi-regularity, and $\Omega(\gamma z_0) = \gamma\Omega(z_0)$; hence $\Gamma_{\Omega(\gamma z_0)} = \gamma\,\Gamma_{\Omega(z_0)}\gamma^{-1}$ lies strictly between $\{\mathrm{id}\}$ and $\Gamma$ whenever $\Gamma_{\Omega(z_0)}$ does.

Derived here, not stated in the source: in property 3 the second inequality is read for $T > 0$, since both sides vanish at $T = 0$, and the conclusion is for the angular frequency vector $\Omega(z_0)$ of the given solution, which is what the source's proof computes; there $\Omega_\ell(z_0) \le 0 < R \le \Omega_j(z_0)$, and transitivity gives a $\gamma \in \Gamma$ with $\gamma(j) = \ell$ that does not fix $\Omega(z_0)$.

Derived here, not stated in the source: the full-measure statement of Theorem 1 can fail for an infinite invariant measure on the non-compact $\mathbb{C}_\bullet^n$. For $n = 1$ and $\dot z = z$, the flow $z \mapsto e^t z$ preserves the infinite measure $dr\,d\theta/r$, and for the bounded continuous $f(z) = \sin\big(\log\max(\log|z|, 1)\big)$ the averages $\frac{1}{T}\int_0^T f(e^t z_0)\,dt$ converge for no $z_0$, since $\int_0^T \sin(\log t)\,dt = \frac{T}{2}\big(\sin\log T - \cos\log T\big)$; so no point is quasi-regular.

## Sources

- Bick C, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry", *Journal of Nonlinear Science* 27(2) (2017), 605–626, Abstract, Sections 1, 2.1, 2.3, 3.1, 3.2 and 4, Eqs. (11)–(15), Definitions 2–3, Propositions 2–3 and Theorem 1, <https://doi.org/10.1007/s00332-016-9345-2>, PMCID PMC5367817.
