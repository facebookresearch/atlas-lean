# Classifying stack Bμₙ: diagonal, inertia, and the Deligne–Mumford versus Artin dichotomy

Over a field $k$ and an integer $n \ge 1$, the classifying stack $B\mu_n = [\operatorname{Spec}(k)/\mu_n]$ is an Artin stack with finite flat diagonal represented by the $\mu_n$-torsor action and inertia $\mathcal{I}_{B\mu_n} \simeq B\mu_n \times_k \mu_n$; it is Deligne–Mumford if and only if $\operatorname{char}(k) \nmid n$, and strictly Artin when $\operatorname{char}(k) \mid n$.

Let $k$ be a field, let $n \ge 1$ be an integer, and let $\mu_n = \operatorname{Spec}(H)$ be the finite commutative affine $k$-group scheme of $n$-th roots of unity, with Hopf algebra $H = k[t]/(t^n - 1)$, comultiplication $\Delta_H(t) = t \otimes t$, counit $\varepsilon(t) = 1$, and antipode $S(t) = t^{n-1}$. Because $H$ is a free $k$-module of rank $n$, $\mu_n \to \operatorname{Spec}(k)$ is finite locally free of rank $n$, hence finite, flat, and of finite presentation over $k$. Let $B\mu_n := [\operatorname{Spec}(k)/\mu_n]$ denote the classifying stack of fppf $\mu_n$-torsors over $(\mathrm{Sch}/k)_{\mathrm{fppf}}$.

**Theorem (Structure of $B\mu_n$).**

**Artin algebraicity and smooth presentation in every characteristic.** Because $\mu_n \to \operatorname{Spec}(k)$ is flat and of finite presentation, $B\mu_n$ is an algebraic (Artin) stack over $k$ (`Tag 06PL`). Explicitly, the syntomic and fppf Kummer exact sequence

$$1 \longrightarrow \mu_n \longrightarrow \mathbb{G}_{m,k} \xrightarrow{\;(\cdot)^n\;} \mathbb{G}_{m,k} \longrightarrow 1$$

is short exact in every characteristic (`Tag 040N`). Letting $\mathbb{G}_{m,k}$ act on $\mathbb{G}_{m,k}$ by $u \cdot x = u^n x$, the stabilizer of $1$ is $\mu_n$ and the orbit map $(\cdot)^n$ is an fppf surjection. Directly from the torsor descriptions (`Tag 04WM`, `Tag 0CQJ`) and the exact sequence (`Tag 040N`), pushing out an fppf $\mu_n$-torsor $P$ along $\mu_n \hookrightarrow \mathbb{G}_{m,k}$ yields a $\mathbb{G}_{m,k}$-torsor $Q$ equipped with a $\mathbb{G}_{m,k}$-equivariant map $Q \to \mathbb{G}_{m,k}$ for the $n$-th-power action, establishing $B\mu_n \simeq [\mathbb{G}_{m,k} / \mathbb{G}_{m,k}]$ and giving a smooth surjective atlas $\mathbb{G}_{m,k} \to B\mu_n$ of relative dimension $1$ valid in every characteristic.

**Diagonal $\Delta \colon B\mu_n \to B\mu_n \times_k B\mu_n$.** For any $k$-scheme $T$ and pair of $\mu_n$-torsors $(P_1, P_2) \colon T \to B\mu_n \times_k B\mu_n$, the $2$-fiber product $T \times_{B\mu_n \times_k B\mu_n} B\mu_n$ represents the torsor isomorphism sheaf $\mathrm{Isom}_{\mu_n}(P_1, P_2) \cong P_1^{-1} \wedge^{\mu_n} P_2$, which is an fppf $\mu_n$-torsor over $T$ (fppf-locally isomorphic to $\mu_{n,T} \to T$). Pulling back $\Delta$ along $\pi \times \pi \colon \mathrm{Spec}(k) \to B\mu_n \times_k B\mu_n$ yields the action-and-projection map $\mu_n \times_k \mathrm{Spec}(k) \to \mathrm{Spec}(k)$, i.e., $\mu_n \to \mathrm{Spec}(k)$. By effective fpqc descent for affine morphisms, $\Delta$ is representable by schemes, finite, flat (locally free of rank $n$), and of finite presentation.

**Automorphism group and inertia stack.** Because $\mu_n$ is commutative, conjugation is trivial and for every $\mu_n$-torsor $P$ over $T$ we have $\underline{\mathrm{Aut}}_{\mu_n}(P) \cong \mu_{n,T}$ canonically. Hence the inertia stack satisfies

$$\mathcal{I}_{B\mu_n} = B\mu_n \times_{\Delta, B\mu_n \times_k B\mu_n, \Delta} B\mu_n \simeq [\mu_n /_{\mathrm{conj}} \mu_n] \cong B\mu_n \times_k \mu_n,$$

and the automorphism group scheme of the canonical point $\operatorname{Spec}(k) \to B\mu_n$ is $\mu_n$.

**Deligne–Mumford versus strictly Artin dichotomy.** Since $t$ is a unit in $H = k[t]/(t^n - 1)$, the module of Kähler differentials satisfies

$$\Omega^1_{H/k} \cong \frac{k[t]}{(t^n - 1, \, n t^{n-1})}\,dt = \frac{k[t]}{(t^n - 1, \, n)}\,dt.$$

- **Case $\operatorname{char}(k) \nmid n$** (including $\operatorname{char}(k) = 0$ and $n = 1$ in any characteristic): $n \in k^\times$, so $\Omega^1_{H/k} = 0$. Thus $\mu_n \to \operatorname{Spec}(k)$ is finite étale, $\Delta_{B\mu_n}$ is finite étale (hence unramified), the canonical atlas $\operatorname{Spec}(k) \to B\mu_n$ is surjective and étale, and $B\mu_n$ is a **Deligne–Mumford stack**.
- **Case $\operatorname{char}(k) = p > 0$ and $p \mid n$**: write $n = p^r m$ with $r \ge 1$ and $p \nmid m$. Then $n = 0$ in $k$, so $\Omega^1_{H/k} \cong H\,dt$ is free of rank $1$ over $H$ ($\dim_k \Omega^1_{H/k} = n \ge p \ge 2$), and $t^m - 1 \in H$ is a nonzero nilpotent element satisfying $(t^m - 1)^{p^r} = t^n - 1 = 0$. Therefore $\mu_n$ is non-reduced and ramified over $k$, so $\Delta_{B\mu_n}$ is not unramified, and by the unramified-diagonal criterion (`Tag 06N3`) $B\mu_n$ is a **strictly Artin (non-Deligne–Mumford) algebraic stack**.

## Depends on

- [Classifying stack of a group algebraic space and fppf torsors](../fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Equivalence of the group quotient stack with the stack of equivariant torsors](../fibered-categories-and-stacks/group-quotient-stack-and-torsor-description.md)
- [Algebraicity of classifying stacks BG for flat finitely presented group spaces](algebraicity-of-classifying-stacks-bg.md)
- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Characterization of Deligne–Mumford stacks by unramified diagonal](deligne-mumford-characterization-by-unramified-diagonal.md)

## Proof depends on

- [Classifying stack of a group algebraic space and fppf torsors](../fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Equivalence of the group quotient stack with the stack of equivariant torsors](../fibered-categories-and-stacks/group-quotient-stack-and-torsor-description.md)
- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Algebraicity of classifying stacks BG for flat finitely presented group spaces](algebraicity-of-classifying-stacks-bg.md)
- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Characterization of Deligne–Mumford stacks by unramified diagonal](deligne-mumford-characterization-by-unramified-diagonal.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 040N](https://stacks.math.columbia.edu/tag/040N)), Proposition ([Tag 04WM](https://stacks.math.columbia.edu/tag/04WM)), Lemma ([Tag 0CQJ](https://stacks.math.columbia.edu/tag/0CQJ)), Lemma ([Tag 06PL](https://stacks.math.columbia.edu/tag/06PL)), Lemma ([Tag 050Q](https://stacks.math.columbia.edu/tag/050Q)), and Theorem ([Tag 06N3](https://stacks.math.columbia.edu/tag/06N3)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §8.1.12, Example 8.3.4, and §12.2.
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Example 4.6.1 and §8.1.
