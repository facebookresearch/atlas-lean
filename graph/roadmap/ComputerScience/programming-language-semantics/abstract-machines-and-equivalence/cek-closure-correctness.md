# The CEK machine implements call-by-value closure reduction

Let $t$ be any closed untyped lambda term and $(\lambda.\,u)[e]$ any value
of the call-by-value calculus of closures $\lambda\hat\rho$. Use the same
terms and environments on both sides: index $i\ge 1$ in the calculus is
$x_{i-1}$ on the machine, and a value $(\lambda.\,u)[e]$ is written as the
machine closure $\langle u,e\rangle$, storing the body. This notation applies
recursively to the entries of $e$.

Write $\bullet$ for the empty environment, $\mathsf{mt}$ for the empty
continuation, $\longrightarrow_v^*$ for zero or more left-to-right
call-by-value steps on closures and $\longrightarrow_{\mathrm{CEK}}^*$ for
zero or more machine transitions. Then

$$
t[\bullet]\longrightarrow_v^*(\lambda.\,u)[e]
\quad\Longleftrightarrow\quad
\mathsf{eval}(t,\bullet,\mathsf{mt})\longrightarrow_{\mathrm{CEK}}^*
\mathsf{ret}(\langle u,e\rangle,\mathsf{mt}).
$$

## Depends on

- [Untyped lambda terms for the CEK machine](../cek-machine/tm.md)
- [Well-scoped de Bruijn terms](../../type-systems-and-lambda-calculi/normalization-by-evaluation-and-binders/de-bruijn-and-locally-nameless-terms/scoped-at.md)
- [Closures of the CEK machine](../cek-machine/clos.md)
- [Continuations of the CEK machine](../cek-machine/kont.md)
- [States of the CEK machine](../cek-machine/state.md)
- [Transitions of the CEK machine](../cek-machine/step.md)
- [Call-by-value reduction in the calculus of closures](call-by-value-closure-reduction.md)

## Proof depends on

No further prerequisites.

## Sources

- Małgorzata Biernacka and Olivier Danvy, [*A Concrete Framework for Environment Machines*](https://ii.uni.wroc.pl/~mabi/papers/biernacka-danvy-tocl06.pdf), ACM Transactions on Computational Logic 9(1), article 6 (2007), authors' copy dated 3 February 2006: §1, p. 2 (indices), §2.4, p. 7 (closed terms and call-by-value strategy), §4.2, p. 17 (initial call, transitions and return), and §4.3, Theorem 3, p. 18 (equivalence with closure reduction).
