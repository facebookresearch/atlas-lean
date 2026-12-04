---
declaration: class
---

# Two-truncated quasi-category

A two-truncated quasi-category is a two-truncated simplicial set $V$ with
the following three existence properties.

- Every pair $f\in E_V(x_0,x_1)$, $g\in E_V(x_1,x_2)$ has an edge
  $h\in E_V(x_0,x_2)$ and a composition triangle for $(f,g,h)$.
- For every four vertices and six edges $e_{ij}\in E_V(x_i,x_j)$ with $i<j$,
  put $T_{ijk}=\operatorname{Comp}_V(e_{ij},e_{jk},e_{ik})$. Given witnesses of
  $T_{012}$, $T_{123}$ and $T_{013}$, there is a witness of $T_{023}$.
- With the same notation, given witnesses of $T_{012}$, $T_{123}$ and
  $T_{023}$, there is a witness of $T_{013}$.

These data assert existence of completions. They supply no chosen filler
operation and no three-simplex of $V$.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.Quasicategory₂, source lines 53–78.
