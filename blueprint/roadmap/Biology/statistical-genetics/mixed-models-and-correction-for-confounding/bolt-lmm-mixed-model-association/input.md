# Input

Ordered SNP blocks and an individual-fold partition. The level-0 grid spans
`[0.01,0.99]` with at least two equally spaced values. `Q` indexes a nonempty level-1 grid
of heritabilities strictly between zero and one, ensuring positive stacking penalties.
Covariate columns are independent, and `N > C` gives positive residual degrees of freedom.
