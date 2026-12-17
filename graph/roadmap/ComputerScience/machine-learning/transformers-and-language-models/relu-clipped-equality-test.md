# A ReLU network computes clipped absolute difference

Write $\rho(u)=\max\{0,u\}$. There is a feedforward network with rational weights and biases, each of whose layers applies an affine map followed by coordinatewise $\rho$, that maps every $(x,y)\in\mathbb R^2$ to $\min\{1,|x-y|\}$. On integer inputs its output is $0$ for equal inputs and $1$ for unequal inputs.

## Depends on

None.

## Proof depends on

None.

## Sources

- Marco Sälzer, Eric Alsmann and Martin Lange, "Transformer Encoder Satisfiability: Complexity and Impact on Formal Reasoning", ICLR (2025), arXiv:2405.18548v3, Appendix B, Lemma 4(3), p. 15.
