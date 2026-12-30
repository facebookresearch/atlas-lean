# Subtyping of encoded SK terms implies convertibility

In $F^\omega_{\cdot\cdot}$, let $*=\bot..\top$, where $\bot$ and $\top$ denote the bottom and top types. A kind $A..B$ is a type interval with lower bound $A$ and upper bound $B$. Use the following ordered context $\Gamma_{\mathrm{SK}}$ of type-variable declarations:

$$
\begin{aligned}
S & : *,\\
K & : *,\\
\odot & : *\to *\to *,\\
S_r & : (X{:}*)\to(Y{:}*)\to(Z{:}*)\to
  (S\odot X\odot Y\odot Z)..(X\odot Z\odot(Y\odot Z)),\\
S_e & : (X{:}*)\to(Y{:}*)\to(Z{:}*)\to
  (X\odot Z\odot(Y\odot Z))..(S\odot X\odot Y\odot Z),\\
K_r & : (X{:}*)\to(Y{:}*)\to(K\odot X\odot Y)..X,\\
K_e & : (X{:}*)\to(Y{:}*)\to X..(K\odot X\odot Y).
\end{aligned}
$$

Here $(X{:}J)\to L$ is a dependent arrow kind binding $X$ in $L$, and the binder is omitted when the codomain is independent of it. The notation $A\odot B$ means applying the operator variable $\odot$ to the types $A$ and $B$ in that order; chains of $\odot$ associate to the left. Well-formedness of an interval requires both endpoints to be proper types, not a prior proof that the lower bound is a subtype of the upper bound.

Encode pure SK terms recursively by $\ulcorner S\urcorner=S$, $\ulcorner K\urcorner=K$, and $\ulcorner s\,t\urcorner=\ulcorner s\urcorner\odot\ulcorner t\urcorner$. The unquoted $S$ and $K$ on the right of the first two clauses are the type variables in the context. Every encoded term has kind $*$ by induction on its syntax.

**Lemma.** For all pure SK terms $s,t$, if $\Gamma_{\mathrm{SK}}\vdash\ulcorner s\urcorner\le\ulcorner t\urcorner:*$ in the declarative system, then $s=_{\mathrm{SK}}t$.

## Depends on

- [The calculus F-omega with type intervals](f-omega-with-type-intervals.md)
- [The extended SK order is conservative on pure terms](extended-sk-order-is-conservative.md), for SK terms and convertibility

## Proof depends on

- [Completeness of canonical subtyping](canonical-subtyping-is-complete.md), to replace the declarative derivation by a canonical one
- [The extended SK order is conservative on pure terms](extended-sk-order-is-conservative.md), to remove the effect of extrema via the parallel-reduction join

## Proof sketch

An intermediate type need not be an encoding. For instance, all three comparisons in the following chain are at kind $*$ under $\Gamma_{\mathrm{SK}}$:

$$
S\le K\odot S\odot(K\odot\top\odot S)
 \le K\odot S\odot\top\le S.
$$

The outer comparisons use K expansion and contraction, and the middle one uses the K equation inside an argument of $\odot$. Thus an induction assuming that every intermediate type decodes to a pure term would fail even for a comparison of $S$ with itself.

Canonical completeness applies to the normalized context and endpoints. The declarations in $\Gamma_{\mathrm{SK}}$ have normal kinds, and every application of $\odot$ in an endpoint or a bound is fully applied at proper type kind, so the displayed context and endpoints are already in canonical form. The translation in §6, step (2), gives a reduced derivation of the comparison. It discards higher-order subtyping judgments and the rules for arrows, universals, and variable subsumption, but retains CST-Bot and CST-Top. This is a translation of derivations, not a restriction on the intermediate types in the original derivation.

In the decoding of §6, step (3), the encoded constants and applications decode back to their SK syntax, and the extremal types decode to the added constants $\bot$ and $\top$. The two endpoints of each instantiated equation interval are identified by the corresponding SK equation; the extremal comparisons are accounted for by the extended order's bottom and top rules. Decoding yields $s\le_{\mathrm{SK}}t$. The conservativity lemma then gives $s=_{\mathrm{SK}}t$ because both endpoints are pure.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, *A Theory of Higher-Order Subtyping with Type Intervals*, 2021, [published article](https://doi.org/10.1145/3473574); [extended version](https://arxiv.org/pdf/2107.01883v1), §2.2, p. 6, for interval formation; §5.1.2, Lemma 5.3(2), p. 23; and §6, Theorem 6.1, pp. 24–25, for the declarations, the example through $\top$, and converse steps (1)–(4). The proof is mechanized in the Agda module named in §6.
- Used in the proof: [Reduced canonical subtyping and decoding](https://arxiv.org/pdf/2107.01883v1#page=25), §6, steps (2)–(3): translation under $\Gamma_{\mathrm{SK}}$ to the reduced system, then decoding its comparisons into the extended SK order
