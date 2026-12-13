# Nivasch's improved bounds for Davenport–Schinzel sequences

Nivasch determined the leading term of the exponent in the length of Davenport–Schinzel sequences of every even order, improving the Agarwal–Sharir–Shor upper bounds.

**Theorem (Nivasch, 2010).** An *$(n, s)$ Davenport–Schinzel sequence* is a finite sequence over an alphabet of $n$ symbols with no two equal adjacent elements and no alternating subsequence $a \cdots b \cdots a \cdots b \cdots$ of length $s + 2$ for distinct symbols $a, b$; $\lambda_s(n)$ is the maximum length of such a sequence, and $\alpha(n)$ is the inverse Ackermann function. Here $\alpha$ is the inverse Ackermann function as normalized by Nivasch; the variants in the literature differ by bounded amounts, which only changes the constants inside the $O(\cdot)$ terms below. For every fixed integer $t \ge 1$, with $s = 2t + 2$, as $n \to \infty$,

$$
\lambda_s(n) \le n \cdot 2^{\,\alpha(n)^t / t! + O(\alpha(n)^{t-1})},
$$

$$
\lambda_{s+1}(n) \le n \cdot 2^{\,\alpha(n)^t \log_2 \alpha(n) / t! + O(\alpha(n)^{t})},
$$

and the first bound matches the Agarwal–Sharir–Shor lower bound $\lambda_s(n) \ge n \cdot 2^{\alpha(n)^t / t! - O(\alpha(n)^{t-1})}$ in the leading term of the exponent.

## Expansion

Nivasch first sharpens the Agarwal–Sharir–Shor block decomposition, obtaining a recurrence for $\lambda_s(n, m)$ (the maximum length of a sequence made of $m$ blocks) whose solution has exponent $\alpha(n)^t/t!$ to leading order instead of $\alpha(n)^t$. He then develops a second technique, related to his work on stabbing interval chains, that re-derives these bounds and also bounds sequences avoiding catenated permutations, the formation-free sequences introduced by Klazar. For odd orders the same recurrences leave an extra factor $\log_2 \alpha(n)$ in the exponent. The matching lower bound for even orders comes from the Agarwal–Sharir–Shor construction, of which Nivasch gives a simpler variant.

Key unstated prerequisites needed before this node is ready for formalization:

- Davenport–Schinzel sequences, blocked sequences and the parameter $\lambda_s(n, m)$
- The inverse Ackermann function and the Ackermann hierarchy used to solve the recurrences
- Agarwal–Sharir–Shor lower-bound constructions for even orders

## Depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)

## Proof depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)

## Sources

- G. Nivasch, "Improved bounds and new techniques for Davenport–Schinzel sequences and their generalizations", *Journal of the ACM* 57(3) (2010), 1–44, [https://doi.org/10.1145/1706591.1706597](https://doi.org/10.1145/1706591.1706597) (main upper-bound theorem in Section 1, stated in the abstract).
