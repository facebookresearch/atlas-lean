# The term model and category of contexts of the cwf-calculus

The *term model* of each of the [cwf-calculi](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T$, $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ and $\mathcal T^{\mathrm I,\Pi}$ has as contexts the derivable $\Gamma \vdash$ modulo derivable $\Gamma = \Gamma' \vdash$, as substitutions from $\Gamma$ to $\Delta$ the derivable $\Gamma \vdash \gamma : \Delta$ modulo derivable $\Gamma \vdash \gamma = \gamma' : \Delta$, as types over $\Gamma$ the derivable $\Gamma \vdash A$ modulo derivable $\Gamma \vdash A = A'$, and as terms of type $A$ the derivable $\Gamma \vdash a : A$ modulo derivable $\Gamma \vdash a = a' : A$, with the operations induced by the syntax. Its *category of contexts* has these contexts as objects and these substitutions as arrows, composed by $\circ$ with identities $\mathrm{id}_\Gamma$.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)

## Proof depends on

None.

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): Definition 3.1 (the category of contexts of a cwf, p. 5), Definition 3.6 (the term model, p. 9), and §4.3 (the extension of the term model to $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$, p. 20).
