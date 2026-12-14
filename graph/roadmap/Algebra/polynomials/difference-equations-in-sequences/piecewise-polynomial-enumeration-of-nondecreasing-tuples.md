# A piecewise polynomial map enumerates the nondecreasing tuples of natural numbers

For $n \ge 1$, let $T_n$ be the sequence of all nondecreasing $n$-tuples of nonnegative integers, listed in ascending colexicographic order. There is a piecewise polynomial map $\mathbf{p} \colon \mathbb{A}^n_{\mathbb{Q}} \to \mathbb{A}^n_{\mathbb{Q}}$ such that the sequence defined by $\mathbf{x}_0 = (0, \dots, 0)$ and $\mathbf{x}_{i+1} = \mathbf{p}(\mathbf{x}_i)$ is $T_n$.

## Depends on

- [Orbits of piecewise polynomial maps as solutions of difference equations](orbits-of-piecewise-polynomial-maps-as-solutions-of-difference-equations.md), for the meaning of piecewise polynomial

## Proof depends on

None.

## Proof sketch

To find the next tuple, take the first index $r<n$ with $x_r\ne x_{r+1}$, if it exists. Increment $x_r$, reset every earlier coordinate to zero and keep the later coordinates unchanged. If all entries are equal, increment the last coordinate and reset the preceding ones to zero. In ascending colexicographic order this changes the rightmost possible suffix as little as possible and then takes the smallest admissible prefix. The cases depend on polynomial equalities and their negations, and each update is polynomial. The reset in the first case is needed: after $(1,1,2)$ comes $(0,2,2)$, not $(1,2,2)$.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2 (Lemma 4.9, §4.3; the successor rule above explicitly resets the earlier coordinates).
