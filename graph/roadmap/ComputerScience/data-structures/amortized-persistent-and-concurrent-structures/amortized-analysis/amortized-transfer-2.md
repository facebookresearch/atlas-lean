# Amortized Transfer

The amortized structure on `T` obtained from
`Tr : AmortizedTransfer Op S T Base`: its arity is `Base.arity`, its
execution, invariant, cost, and bound are `Tr.exec'`, `Tr.inv'`,
`Tr.cost'`, and `Tr.U'`, and its potential is
`fun t => Base.Phi (Tr.hom t)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, the `Amortized2` sublocale.)
