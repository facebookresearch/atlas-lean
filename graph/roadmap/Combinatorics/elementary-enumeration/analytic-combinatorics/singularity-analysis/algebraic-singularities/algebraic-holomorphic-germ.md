# Algebraic holomorphic germs

A [holomorphic germ](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md) $f$ at $a\in\mathbb C$ is **algebraic** if there are a nonzero polynomial $P\in\mathbb C[z,y]$ and a holomorphic representative $F$ of $f$ such that $P(z,F(z))=0$ on a neighbourhood of $a$. Its **algebraic degree** is the least degree in $y$ among all such polynomials. If no such polynomial exists, the germ has no algebraic degree.

A formal series $A\in\mathbb C[[z]]$ is **algebraic** if some nonzero $P\in\mathbb C[z,y]$ satisfies $P(z,A)=0$ in the formal series ring, with $z$ the formal indeterminate. No convergence is required.

For a nonzero $P\in\mathbb C[z,y]$ and a nonempty, open, simply connected set $U\subseteq\mathbb C$, a **branch** of $P=0$ on $U$ is a specified single-valued function $F:\mathbb C\to\mathbb C$ that is holomorphic on $U$ and satisfies $P(z,F(z))=0$ for every $z\in U$. Its values outside $U$ are unrestricted.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7, Definition VII.6 and (76), printed p. 494; Note VII.32, printed p. 494 (formal convention); §VII.7.1, branch convention after (78), printed p. 495. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
