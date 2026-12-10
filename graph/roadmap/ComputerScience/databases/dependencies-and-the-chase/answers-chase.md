# The chase preserves answers on satisfying relations

For a finite input attribute
type `A` and finite sets `F` of functional and `J` of join dependencies with every `j ∈ J`
over the input schema (`j.IsOver Finset.univ`), with linearly ordered variables where the fd
rule keeps the smaller variable, on every finite relation `r` over the input schema that
satisfies `F` on `A` and every join dependency of `J`, the answers of `chase F J hJ q` and of
`q` agree.
