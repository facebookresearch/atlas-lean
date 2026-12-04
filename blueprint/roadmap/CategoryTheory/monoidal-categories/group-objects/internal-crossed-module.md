# Internal crossed modules

In a cartesian category, an internal crossed module is a group homomorphism
$\partial:H\to G$ and a right action $H\times G\to H$ by group automorphisms:
$h\triangleleft1=h$, $(h\triangleleft g)\triangleleft g'=h\triangleleft(gg')$,
and $(hh')\triangleleft g=(h\triangleleft g)(h'\triangleleft g)$.
The remaining laws are equivariance and the Peiffer identity:
$$
\partial(h\triangleleft g)=g^{-1}\partial(h)g,\qquad
h'\triangleleft\partial(h)=h^{-1}h'h.
$$
All data and equations are internal; no ring or differential-geometric
hypothesis is part of this definition.

## Depends on

- [Group objects in a cartesian monoidal category](group-object.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.9, complete crossed-module datum before (3.9.1). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  These locators refer to the August 7, 2009 beta; print numbering remains to verify.
