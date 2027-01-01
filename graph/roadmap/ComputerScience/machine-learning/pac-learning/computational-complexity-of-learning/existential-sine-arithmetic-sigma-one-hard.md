# Existential sine arithmetic is hard for recursively enumerable sets

Let $E_{\sin}$ be truth of existential sentences over the ordered real field with sine. **Theorem.** For every $A\subseteq\mathbb N$ in $\Sigma^0_1$, there exists a total computable map $n\mapsto\varphi_n$ to those sentences such that $n\in A$ if and only if $\varphi_n$ is true over the reals. Thus $E_{\sin}$ is $\Sigma^0_1$-hard under computable many-one reductions.

## Proof

With $\mathbb N=\{0,1,2,\ldots\}$, the following existential formula holds for a real $x$ exactly when $x\in\mathbb N$:

$$
\exists p\,\bigl(3<p\land p<4\land \sin(p)=0\land \sin(px)=0\land(x=0\lor 0<x)\bigr).
$$

The only sine zero in $(3,4)$ is $\pi$, and the zeros of sine are the integer multiples of $\pi$. The formula therefore needs no symbol for $\pi$. Here $3$ and $4$ abbreviate sums of $1$.

By the Davis–Putnam–Robinson–Matiyasevich theorem there are a nonnegative integer $k$ and an integer-coefficient polynomial $P$ such that $n\in A$ exactly when $P(n,y_1,\ldots,y_k)=0$ for some $y_1,\ldots,y_k\in\mathbb N$. For each $n$, substitute its numeral, move negative-coefficient terms to the other side of the equality, and existentially quantify real witnesses $y_i$, constraining each by the displayed formula. This gives the required computable map.

## Remarks

The proof of Theorem 13 in the arXiv version isolates $2\pi$ and uses $\sin(2\pi x)=0$, which with $x\ge0$ defines the nonnegative half-integers. Isolating $\pi$ instead gives the natural numbers directly.

## Depends on

- [Flat sine constraints capture existential sine arithmetic](flat-sine-constraints.md) — for the syntax and interpretation of $E_{\sin}$.
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Section III, the lower bound for the equality-allowing theory in Theorem 13 and its proof (p. 7) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1).
