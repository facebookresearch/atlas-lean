# Leaf-pattern probability in the intron gain–loss model

For root parameters `θ` and
subtrees `t₁` and `t₂` below the root's children, `leafPatternProb θ t₁ t₂ x` is the site
likelihood `PhyloCSF.siteLik` of the tree `rootedTree θ t₁ t₂` with root law
`(1 - θ.pi, θ.pi)` at the pattern `x : L → Fin 2`: Felsenstein's likelihood with the indicator of
`x` as leaf data (`PhyloCSF.leafData x`), the sum, over the assignments of states to all nodes
that give each leaf the state `x` assigns to its label, of the probability of the root's state
times the product of the branch weights from each node's state to its children's. In the intron
model the branches of `t₁` and `t₂` also carry gain–loss matrices.

## Sources

- H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79, Methods, Equations 3 to 5.
