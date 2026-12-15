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

The source's claims beyond the statement above.

The standing assumptions: "we assume that $F$ is such that (a) the dynamics of (11) are well defined on $\mathbb{C}_\bullet^n$, (b) we have $\omega(z)\subset\mathbb{C}_\bullet^n$ for all $z\in\mathbb{C}_\bullet^n$ and (c) the derivative $C_k'(z(t)):=\frac{d}{dt}C_k(z(t))$ exists for any trajectory $z(t)$" (Section 3.1). Quasi-regular points: "Let $X$ be a compact differentiable manifold with a flow $\Phi_t:X\to X$, $t\in\mathbb{R}$", and Theorem 1 (Schwartzman 1957; Oxtoby 1952): "The set of points which are not quasi-regular has zero measure with respect to every finite measure on $X$ that is invariant under the flow $\Phi_t$." (Section 2.1). The convention for averages: "The limit exists in particular for every quasi-regular initial condition $x_0$, and henceforth, we will always assume that $x_0\in X$ is quasi-regular when averages (7) are evaluated." (Section 2.3).

Definition 3: "A compact, connected, chain-recurrent and dynamically invariant set $A\subset\mathbb{C}_\bullet^n$ is a *weak chimera* for (11) if $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(\varphi_0)}\subsetneq\Gamma$ for all $\varphi_0\in A$. If a weak chimera $A$ supports an SRB measure, then it is called *observable* and we have $\{\mathrm{id}\}\subsetneq\Gamma_{\Omega(A)}\subsetneq\Gamma$." (Section 3.1).

Proposition 2: "Suppose that $z(t)$ is a solution of (11) such that there are $j\neq\ell$, $M,R>0$ such that $\Delta\arg C_\ell(\gamma_T)<M$ and $\Delta\arg C_j(\gamma_T)>RT$ for all $T$. Then, $\Gamma_{\Omega(A)}\subsetneq\Gamma$." Its proof: "Immediate from $\Omega_k(z_0)=\lim_{T\to\infty}\frac{1}{T}\Delta\arg C_k(\gamma_T)$." Before it, the source says that "such dynamics are observed for "pure amplitude chimeras" (Zakharova et al. 2014), and thus, our definition is sufficiently general to provide a rigorous framework for such chimeras", and that systems of the form (11) describe "more general oscillator models where "amplitude-mediated chimeras" have been observed (Sethia et al. 2013)" (Section 3.1).

Proposition 3: "If $A\subset\mathbb{T}^n$ is a weak chimera, so is $\gamma A$ for any $\gamma\in\Gamma$." Its proof: "The assertion follows directly from $\Gamma$-equivariance of $F$." (Section 3.1). The inclusions of property 1 are the source's (15) (Section 3.2). Of their converse, the source says: "Symmetries of solutions automatically imply angular frequency synchronization. We show that the presence of such symmetries is not necessary by giving a result for the existence of weak chimeras without instantaneous or setwise symmetries for coupled phase oscillators." (Abstract).

The original definition, for phase oscillators: "a compact, connected, chain-recurrent, and dynamically invariant set $A\subset\mathbb{T}^n$ is a weak chimera if there are distinct oscillators $j,k,\ell$ such that $\Omega_j(\varphi_0)=\Omega_k(\varphi_0)\neq\Omega_\ell(\varphi_0)$ for all $\varphi_0\in A$" (Section 1, after Ashwin and Burylko 2015). The source compares: "Compared to the original definition of a weak chimera in (Ashwin and Burylko 2015), Definition 3 is more restrictive. More precisely, for $A$, we require that frequency synchronization is only relevant for a weak chimera if the oscillators are related by symmetry. By contrast, the original definition considers the set $\Theta(A)=\{\gamma\in S_n : \gamma\Omega(A)=\Omega(A)\}$", rather than the isotropy subgroup of $\Omega(A)$ in $\Gamma$. Its example is a $\mathbb{Z}_n$-equivariant but not $S_n$-equivariant phase oscillator system, "for example, a nonlocally coupled ring of phase oscillators", with a synchronous solution $\varphi_0$, for which $\Theta(\varphi_0)=S_n\supsetneq\mathbb{Z}_n$ (Section 4).

## Sources

- Bick C, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry", *Journal of Nonlinear Science* 27(2) (2017), 605–626, Abstract, Sections 1, 2.1, 2.3, 3.1, 3.2 and 4, Eqs. (11)–(15), Definitions 2–3, Propositions 2–3 and Theorem 1, <https://doi.org/10.1007/s00332-016-9345-2>, PMCID PMC5367817.
