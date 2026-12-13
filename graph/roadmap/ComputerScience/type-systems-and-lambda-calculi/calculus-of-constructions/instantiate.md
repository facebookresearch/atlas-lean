# Instantiating the bound variable

For a body $b$ in scope $n + 1$ and a pseudo-term $a$ in
scope $n$, the instantiation $b[x := a]$ substitutes $a$ for the bound variable $0$ of $b$ and
lowers the other indices by one: the de Bruijn form of the substitution of Barendregt, *Lambda
calculi with types*, Definition 2.1.5.
