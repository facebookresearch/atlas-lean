# Weak chimeras as partial isotropy of the angular frequency vector

A weak chimera is a compact, connected, chain-recurrent invariant set of an equivariant oscillator network on which the angular frequency vector is fixed by some but not all nontrivial symmetries.

**Setting.** Let $n \ge 1$ and let $\Gamma \subseteq S_n$ be a transitive group of permutations: for all $i, j$ there is $\gamma \in \Gamma$ with $\gamma(i) = j$. The [state space](oscillator-state.md) is $\mathbb{C}_\bullet^n = (\mathbb{C}\setminus\{0\})^n$, on which $\Gamma$ acts by permuting coordinates, $(\gamma z)_k = z_{\gamma^{-1}(k)}$, and likewise on $\mathbb{R}^n$. Let $F : \mathbb{C}_\bullet^n \to \mathbb{C}^n$ be continuous and $\Gamma$-equivariant, $F(\gamma z) = \gamma F(z)$, and let $\varphi$ be a continuous flow on $\mathbb{C}_\bullet^n$ that commutes with $\Gamma$, $\varphi_t(\gamma z) = \gamma\,\varphi_t(z)$, and solves the oscillator system $\dot z_k = z_k F_k(z)$: for every $z$, $k$ and $t$, $\frac{d}{dt}\big(\varphi_t(z)\big)_k = \big(\varphi_t(z)\big)_k\, F_k(\varphi_t(z))$.

A configuration $z$ [has angular frequency vector](has-angular-frequency.md) $\omega \in \mathbb{R}^n$ if, for every $k$, $t \mapsto \operatorname{Im} F_k(\varphi_t(z))$ is integrable on $[0, T]$ for every $T > 0$ and

$$\frac{1}{T}\int_0^T \operatorname{Im}F_k(\varphi_t(z))\,dt \to \omega_k \qquad (T \to \infty).$$

Write $\Gamma_\omega = \{\gamma \in \Gamma : \gamma\omega = \omega\}$ for the isotropy subgroup.

**Definition.** A set $A \subseteq \mathbb{C}_\bullet^n$ is a *weak chimera* if it is compact, connected (in particular nonempty), [chain-recurrent](is-chain-recurrent.md) and invariant under the flow, $\varphi_t(A) \subseteq A$ for every $t \in \mathbb{R}$, and

$$\{\mathrm{id}\} \subsetneq \Gamma_{\omega} \subsetneq \Gamma\qquad\text{whenever } z \in A \text{ has angular frequency vector } \omega.$$

The condition constrains only the points at which the angular frequency vector exists; convergence at every point is not required.

**Properties.**

1. Let $A$ be compact and invariant, and let $\mu$ be a [unique ergodic invariant probability measure on $A$](is-unique-ergodic-invariant-probability.md): a probability measure concentrated on $A$, preserved by every $\varphi_t$, ergodic for the flow, and the only invariant probability measure concentrated on $A$. Write $\Omega(A) = \int_A \operatorname{Im}F\,d\mu$ for the [average frequency](average-frequency.md) (the integral being $0$ when $\operatorname{Im} F$ is not $\mu$-integrable on $A$), $T(A) \subseteq \Gamma$ for the [instantaneous symmetry group](instantaneous-symmetry.md) of the elements fixing every point of $A$, and $\Sigma(A) \subseteq \Gamma$ for the [setwise symmetry group](setwise-symmetry.md) of the elements with $\gamma A = A$. Then

    $$\{\mathrm{id}\} \subseteq T(A) \subseteq \Sigma(A) \subseteq \Gamma_{\Omega(A)} \subseteq \Gamma.$$

2. If $A$ is a weak chimera, then so is $\gamma A$ for every $\gamma \in \Gamma$.
3. Let $z$ have angular frequency vector $\omega$, and suppose there are $j \ne \ell$ and $M, R > 0$ with $\int_0^T \operatorname{Im}F_\ell(\varphi_t(z))\,dt < M$ and $\int_0^T \operatorname{Im}F_j(\varphi_t(z))\,dt > RT$ for all $T > 0$. Then $\Gamma_\omega \ne \Gamma$.

## Remarks

**The source's versions.** The standing assumptions on $F$: (a) (11) generates well-defined dynamics on $\mathbb{C}_\bullet^n$, (b) $\omega(z)\subset\mathbb{C}_\bullet^n$ for every $z\in\mathbb{C}_\bullet^n$, and (c) along every trajectory $z(t)$ the derivative $C_k'(z(t)):=\frac{d}{dt}C_k(z(t))$ exists (Section 3.1). Quasi-regular points: for a flow $\Phi_t:X\to X$, $t\in\mathbb{R}$, on a compact differentiable manifold $X$, Theorem 1 (Schwartzman 1957; Oxtoby 1952) says that the points that fail to be quasi-regular form a set of measure zero for every finite $\Phi_t$-invariant measure on $X$ (Section 2.1). The convention for averages: the limit exists, in particular, for every quasi-regular initial condition $x_0$, and from then on $x_0\in X$ is always taken quasi-regular whenever averages (7) are computed (Section 2.3).

Definition 3: a *weak chimera* for (11) is a compact, connected, chain-recurrent, dynamically invariant set $A\subset\mathbb{C}_\bullet^n$ with $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(\varphi_0)}\subsetneq\Gamma$ for every $\varphi_0\in A$; a weak chimera $A$ carrying an SRB measure is termed *observable*, and then $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(A)}\subsetneq\Gamma$ (Section 3.1).

Proposition 2: if a solution $z(t)$ of (11) has $j\neq\ell$ and $M,R>0$ with $\Delta\arg C_\ell(\gamma_T)<M$ and $\Delta\arg C_j(\gamma_T)>RT$ for every $T$, then $\Gamma_{\Omega(A)}\subsetneq\Gamma$; by its proof, this follows at once from $\Omega_k(z_0)=\lim_{T\to\infty}\frac{1}{T}\Delta\arg C_k(\gamma_T)$. Before it, the source says that such dynamics occur for *pure amplitude chimeras* (Zakharova et al. 2014), so that its definition is general enough to treat such chimeras rigorously, and that systems of the form (11) describe oscillator models of a more general kind, in which *amplitude-mediated chimeras* have been seen (Sethia et al. 2013) (Section 3.1).

Proposition 3: for a weak chimera $A\subset\mathbb{T}^n$ and any $\gamma\in\Gamma$, $\gamma A$ is a weak chimera too, which its proof derives directly from the $\Gamma$-equivariance of $F$ (Section 3.1). The inclusions of property 1 are the source's (15) (Section 3.2). Of their converse, the source says that a solution's symmetries automatically force its angular frequencies to synchronize, and that such symmetries are not needed: it shows that weak chimeras exist for coupled phase oscillators with neither instantaneous nor setwise symmetries (Abstract).

The original definition, for phase oscillators: a compact, connected, chain-recurrent, dynamically invariant set $A\subset\mathbb{T}^n$ is a weak chimera when some three distinct oscillators $j,k,\ell$ satisfy $\Omega_j(\varphi_0)=\Omega_k(\varphi_0)\neq\Omega_\ell(\varphi_0)$ for every $\varphi_0\in A$ (Section 1, after Ashwin and Burylko 2015). The source compares the two: Definition 3 is stricter than Ashwin and Burylko's (2015) original definition, since for $A$ it counts frequency synchronization towards a weak chimera only between oscillators that symmetry relates, whereas the original definition uses the set $\Theta(A)=\{\gamma\in S_n : \gamma\Omega(A)=\Omega(A)\}$, rather than the isotropy subgroup of $\Omega(A)$ in $\Gamma$. Its example is a $\mathbb{Z}_n$-equivariant but not $S_n$-equivariant phase oscillator system, such as a phase-oscillator ring with nonlocal coupling, with a synchronous solution $\varphi_0$, for which $\Theta(\varphi_0)=S_n\supsetneq\mathbb{Z}_n$ (Section 4).

## Sources

- Bick C, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry", *Journal of Nonlinear Science* 27(2) (2017), 605–626, Abstract, Sections 1, 2.1, 2.3, 3.1, 3.2 and 4, Eqs. (11)–(15), Definitions 2–3, Propositions 2–3 and Theorem 1, <https://doi.org/10.1007/s00332-016-9345-2>, PMCID PMC5367817.
