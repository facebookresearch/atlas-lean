# Algebraic computation tree

A finite rooted program on `x : Fin n → ℝ` starts with
no ancestor results and has a successful run to a YES or NO leaf for every input `x`. A
one-child vertex performs `+`, `-`, `*`, `/` on two available values or with a real
constant on the left, or takes a square root. Available values are inputs and computed
ancestor results. Division by zero and square roots of negative numbers are forbidden on
reached paths only. Two-child vertices test an available value against zero by `>`, `≥`
or `=`. A run counts all vertices it visits, including the root and leaf.
