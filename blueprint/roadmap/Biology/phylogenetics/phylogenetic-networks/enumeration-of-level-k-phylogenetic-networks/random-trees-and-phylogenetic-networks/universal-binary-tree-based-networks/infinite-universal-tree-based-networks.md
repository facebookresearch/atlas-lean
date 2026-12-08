# Infinitely many universal tree-based networks, parallel arcs allowed

For every
`n > 1` there are infinitely many universal tree-based networks on a set of `n` leaves:
networks on the taxa `Fin n` of which every rooted binary phylogenetic tree is a base tree.
The networks here may have parallel arcs, which the networks of Hayamizu (2016), Definition 1.1,
do not, so this is a consequence of Hayamizu's Theorem 3.1, not that theorem itself. The trees
ranged over are the `(2 * n - 3)‼` rooted binary phylogenetic trees counted by
`MathlibExt.Biology.Phylogenetics.TreeCount.nat_card_rootedBinaryTree`. Networks are counted
as labelled networks, with vertices in `Fin a` and edges in `Fin b`. Theorem 3.1 answers in the
affirmative the question of Francis and Steel, who had exhibited a universal tree-based network
for `n = 3`.

## Sources

- M. Hayamizu, "On the existence of infinitely many universal tree-based networks", Journal of Theoretical Biology 396 (2016), 204–206, https://doi.org/10.1016/j.jtbi.2016.02.023; M. Hayamizu, arXiv:1512.02402 (2015), Section 2 (definitions), Proposition 2.2 and Theorem 3.1, https://doi.org/10.48550/arXiv.1512.02402.
