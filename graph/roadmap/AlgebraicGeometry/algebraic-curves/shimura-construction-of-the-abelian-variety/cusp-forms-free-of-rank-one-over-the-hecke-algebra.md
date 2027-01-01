# Weight-two cusp forms are free of rank one over the Hecke algebra

Let $N$ be a positive integer, $\Gamma$ a group of level $N$, $J$ the Jacobian of its modular curve,
$\mathfrak{T}_{\mathbb{C}} = \mathfrak{T} \otimes_{\mathbb{Q}} \mathbb{C}$ for its [Hecke algebra](hecke-algebra-of-the-modular-jacobian.md)
$\mathfrak{T}$, acting on $D_J$ through $\delta$, and $\mu \colon S_2(\Gamma) \to D_J$ the isomorphism of
[weight-two cusp forms with holomorphic $1$-forms](cusp-forms-as-one-forms-on-the-modular-jacobian.md). Through $\mu$,
$\mathfrak{T}_{\mathbb{C}}$ acts on $S_2(\Gamma)$, $\xi_n$ acting as the [Hecke operator $T_n$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
([comparison](hecke-operators-and-hecke-endomorphisms-under-mu.md)).

Then $S_2(\Gamma)$ is isomorphic to $\mathfrak{T}_{\mathbb{C}}$ as a $\mathfrak{T}_{\mathbb{C}}$-module, hence $D_J$ is, via $\delta$,
$\mathfrak{T}_{\mathbb{C}}$-isomorphic to $\mathfrak{T}_{\mathbb{C}}$.

Shimura takes the first assertion from Theorem 3.51 of his *Introduction to the arithmetic theory of automorphic
functions*, as cited by Shimura (1973), p. 526.

## Depends on

- [The group of level $N$, its modular curve $X_\Gamma$ and the Jacobian $J$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md)
- [The space $S_2(\Gamma)$ of weight-two cusp forms](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)
- [The space $D_J$ of holomorphic $1$-forms and the pullback $\delta$](forms-and-differentials-at-the-origin.md)
- [Complex-linear extension of pullback](pullback-and-composition.md)
- [Hecke endomorphisms $\xi_n$ of $J$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Hecke algebra of the Jacobian of a modular curve](hecke-algebra-of-the-modular-jacobian.md)
- [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](cusp-forms-as-one-forms-on-the-modular-jacobian.md)
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
- [Hecke operators on cusp forms and Hecke endomorphisms of the Jacobian](hecke-operators-and-hecke-endomorphisms-under-mu.md), for the action of $\xi_n$ as $T_n$

## Proof depends on

- [The complex-linear isomorphism $\mu \colon S_2(\Gamma) \to D_J$](cusp-forms-as-one-forms-on-the-modular-jacobian.md)
- [Generation of $\mathfrak{T}$ by the $\xi_n$ and the action of $\mathfrak{T}_{\mathbb{C}}$ on $D_J$ by pullback](hecke-algebra-of-the-modular-jacobian.md)
- [Hecke operators on cusp forms and Hecke endomorphisms of the Jacobian](hecke-operators-and-hecke-endomorphisms-under-mu.md): $\mu \circ T_n = \delta\xi_n \circ \mu$ for every $n \ge 1$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- Theorem 3.51 of Shimura's *Introduction*, as cited by Shimura (1973), p. 526, for the module $S_2(\Gamma)$:
  there is a cusp form $f \in S_2(\Gamma)$ such that every $g \in S_2(\Gamma)$ has a unique expression
  $g = f \mid t$ with $t \in \mathfrak{T}_{\mathbb{C}}$, where $\xi_n$ acts as $T_n$ for every $n \ge 1$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 526, proof of Theorem 1.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan 11, Iwanami Shoten and Princeton University Press, 1971: Theorem 3.51, as cited in Shimura (1973) above; not read for this page.
- H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, in Current Developments in Mathematics, 1995,
  International Press, 1994, pp. 1–154; read in the authors' version of 9 September 2007: §1.6, Lemma 1.35.
