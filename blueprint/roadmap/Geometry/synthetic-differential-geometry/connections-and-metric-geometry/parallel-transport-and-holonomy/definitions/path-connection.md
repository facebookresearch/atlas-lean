# Path connections in an internal groupoid

Only a cartesian closed category with finite limits and a commutative scalar ring object $R$ is
required.

A path connection is a morphism $\sigma:M^R\to\Phi_1$ taking a path to an
arrow from its value at $0$ to its value at $1$, taking constant paths to
identities and reversed paths to inverses, with

$$
\sigma(\gamma\circ[a,c])=\sigma(\gamma\circ[a,b])\sigma(\gamma\circ[b,c]),
$$

where $[a,b](t)=(1-t)a+tb$. The laws are part of this definition; neither
existence of infinitesimal integrals nor a flow is included.

## Depends on

None.

## Proof depends on

None.

## Expansion

Link these exact notion/result providers:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, beta author draft, 7 August 2009, §5.8, Definition
  5.8.4. [Draft](https://tildeweb.au.dk/au76680/SGM-final.pdf).
