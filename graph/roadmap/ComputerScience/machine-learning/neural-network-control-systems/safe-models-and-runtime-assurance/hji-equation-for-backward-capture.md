# Hamilton–Jacobi–Isaacs equation for backward capture

Let $v$ be the terminal value of the game with a freezing input, with bounded Lipschitz terminal cost $g$ and time interval $[-T,0]$. Use the original field $f$ and input sets $U,D$ to form the Hamiltonian

$$
H(x,p)=\max_{u\in U}\min_{d\in D} p\cdot f(x,u,d),\qquad x,p\in\mathbb R^n.
$$

The value $v$ is a viscosity solution of the terminal problem

$$
\partial_t v+\min\{0,H(x,\nabla_x v)\}=0
\quad\text{on }\mathbb R^n\times(-T,0),\qquad v(x,0)=g(x).
$$

The function $v$ is continuous on $\mathbb R^n\times[-T,0]$. For this backward equation we take the operator in the first-order viscosity definition to be the **negative** of the displayed left side. Thus at an interior contact a $C^1$ test from above gives a nonnegative displayed left side, and a test from below a nonpositive one.

## Remarks

The source's claims beyond the statement above. Mitchell, Bayen and Tomlin, Theorem 2, (6), identify the exact capture tube with the zero sublevel set:

$$
G(\tau)=\{x\in\mathbb R^n:v(x,-\tau)\le 0\},\qquad 0\le\tau\le T.
$$

For the zero level, Lemma 8, Case 2, chooses the bound $\delta>0$ in (24) after fixing the strategy, while (16) supplies that strategy only after the tolerance $\varepsilon=\delta/2$ is fixed, so the argument needs $\delta$ uniform over strategies. The identification with exact capture is not part of the statement above.

## Expansion

- Supply the terminal-payoff game representation invoked in Appendix B, Lemma 7, for the augmented disturbance. The reduction from its Hamiltonian to $\min\{0,H\}$ is the last calculation in Appendix C.
- Separate the capture argument in Appendix C, Lemma 8, from the PDE. Case 2 needs the positive lower bound in (24) uniformly over strategies, which the source does not supply. State the identification at the zero level only from a source that settles it, with any added hypotheses, and distinguish an exact hit from arbitrarily close approaches.

## Depends on

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Backward reachable tube of a closed target](backward-reachable-tube-of-a-closed-target.md)
- [Terminal value of the differential game with a freezing input](terminal-value-with-a-freezing-input.md)
- [Viscosity solution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)
- [Viscosity subsolution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-subsolution.md)
- [Viscosity supersolution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-supersolution.md)

## Proof depends on

## Sources

- I. M. Mitchell, A. M. Bayen and C. J. Tomlin, [*A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*](https://www.cs.ubc.ca/~mitchell/Papers/publishedIEEEtac05.pdf), IEEE Transactions on Automatic Control 50 (2005), §II-B, p. 949, Theorem 2, (4)–(6) and Remark 3; Appendix B–C, pp. 955–956, Lemmas 7–8 and the proof of Theorem 2.
