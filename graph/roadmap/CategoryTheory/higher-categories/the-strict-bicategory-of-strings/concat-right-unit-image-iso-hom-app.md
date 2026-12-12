# Concat Right Unit Image Iso hom app

At a path `p : HomCategory a b`, the forward component of
`concatRightUnitImageIso a b` is `evaluationFunctor a b` applied to the equality cell
`eqToHom (Path.comp_nil p)`, from `p.comp Path.nil` to `p`.
