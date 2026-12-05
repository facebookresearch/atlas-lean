# The calculus of constructions

The pure type system $\lambda C$ with the sorts $*$ and
$\square$, the axiom $* : \square$ and the rules $(*, *)$, $(\square, *)$, $(*, \square)$ and
$(\square, \square)$, where a rule $(s_1, s_2)$ abbreviates $(s_1, s_2, s_2)$. So a triple
$(s_1, s_2, s_3)$ of sorts is a rule exactly when $s_3 = s_2$, and $\lambda C$ is the full pure
type system on its two sorts (Barendregt, *Lambda calculi with types*, Definition 5.2.3 and
Example 5.2.4(2)). This is the two-sort system $\lambda C$, not the calculus of constructions with
a hierarchy of universes of `CSLibExt.Languages.LambdaCalculus.CoC.Typing`.
