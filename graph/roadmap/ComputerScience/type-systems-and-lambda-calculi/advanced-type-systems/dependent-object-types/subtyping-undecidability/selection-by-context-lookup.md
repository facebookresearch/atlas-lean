# Selection by context lookup in D<:

In the original $D_{<:}$ subtyping rules, replace the two selection rules that use a typing judgment about $x$ by the following two rules. Here $\Gamma(x)$ is the type assigned to the bound variable $x$, and $A$ is the single type label.

$$
\frac{\Gamma\vdash\Gamma(x)<:\{A:S..\top\}}{\Gamma\vdash S<:x.A}
\qquad
\frac{\Gamma\vdash\Gamma(x)<:\{A:\bot..U\}}{\Gamma\vdash x.A<:U}.
$$

Leave all other subtyping rules, including transitivity, unchanged. For every well-formed context $\Gamma$ and types $S,U$ closed in it, the resulting system derives $\Gamma\vdash S<:U$ if and only if the original system does.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §3, Figure 3 and Lemma 2, p. 9:5.
