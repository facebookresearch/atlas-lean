# The Grothendieck construction

For a functor $F:C\to\mathrm{Cat}$, the total category has objects $(c,x)$ with $x$ in $F(c)$. An arrow to $(d,y)$ is a pair $(u:c\to d,v:F(u)(x)\to y)$. The identity uses the two identities. To compose with $(w,t)$, compose the base arrows and then use $t\circ F(w)(v)$ in the target fibre, identifying the images by functoriality.

## Idea

An arrow first transports its source into the fibre of its target, where the two objects can be compared.

## Statements

- [The Grothendieck construction: definition](statement.md) (`CategoryTheory.Grothendieck`)
