# $\mathsf{P}$-list-refuters

Let $f, A : \{0,1\}^* \to \{0,1\}$. A map $R$ from
bitstrings to lists of bitstrings is a $\mathsf{P}$-list-refuter for $f$ against $A$ when $R$ is
computable in deterministic polynomial time, every string in the list $R(1^n)$ has length $n$,
and for infinitely many $n$ at least one string $x$ in the list $R(1^n)$ satisfies
$A(x) \ne f(x)$.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.2 (p. 8); not the constant-size list-refuters of Definition 5.1.
