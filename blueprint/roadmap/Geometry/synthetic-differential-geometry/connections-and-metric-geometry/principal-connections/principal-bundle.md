# Principal bundles

Let $\mathcal E$ be a category with finite limits and effective epimorphisms. The torsor definition
below is internal algebra. The enveloping and gauge groupoids may be formed in a topos, or when the
relevant effective quotients exist; no ring or KL axiom is needed.

A **principal $G$-bundle** is an effective epimorphism $P\to M$ with a
right action of a group object $G$, preserving fibres, such that

$$
P\times G\longrightarrow P\times_M P,\qquad(u,g)\longmapsto(u,ug)
$$

is an isomorphism. Thus every fibre is a $G$-torsor. Local triviality in a
chosen open topology, when required, is an additional hypothesis: a local
section identifies the bundle over that open with its product with $G$.
In a topos, epimorphisms are effective, and Kock encodes this data by a
transitive principal groupoid on $M+\{*\}$, with $P$ the arrows $x\to *$
and $G$ the automorphisms of $*$.
The torsor definition itself requires no specific smooth model or KL axiom.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

None.

## Proof depends on

None.

## Expansion

Link these prerequisite articles at their reserved ids when their provider pages are present:

- Group objects in a cartesian monoidal category — `af_eb9c9c378d5c70994855c106` (statement prerequisite).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.6, Definition 5.6.1, Remark 5.6.2 and the torsor reconstruction.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
