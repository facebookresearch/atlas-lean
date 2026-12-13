# Children in the stack tree

For a finite family of stacks $q_i$, $i \in I$, the children
of the root, the pseudo stack `none`, are the indices $j \in I$ whose stack no stack $q_k$,
$k \in I$, encloses; the children of `some i` are the indices $j \in I$ whose stack $q_i$
directly encloses: $q_i \prec_E q_j$ and there is no $k \in I$ with
$q_i \prec_E q_k \prec_E q_j$. They are listed by increasing left position of their stacks
(ties, which do not occur among pairwise juxtaposed stacks, are broken by the order of
$\iota$); for siblings that are pairwise juxtaposed this is the order $\prec_J$ (Ge and Zhang,
*Nucleic Acids Res.* 43(20) (2015) e137, "Assembling the consensus of stacks").
