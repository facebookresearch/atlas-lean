# Relocating one end of a network arc

Work with finite simple directed acyclic graphs with one root of indegree zero and outdegree one, leaves of indegree one and outdegree zero bijectively labelled by a fixed finite set, and all remaining vertices of indegree and outdegree $(1,2)$ or $(2,1)$. Call these last two kinds splits and reticulations, respectively. Tier $k$ means exactly $k$ reticulations. Identify networks up to directed graph isomorphism preserving leaf labels.

An endpoint move chooses an arc $(u,v)$ and a different target arc. Delete $(u,v)$ and subdivide the target with a fresh vertex $w$.

- In a **head move**, $v$ must be a reticulation. Suppress $v$ and add $(u,w)$.
- In a **tail move**, $u$ must be a split. Suppress $u$ and add $(w,v)$.

The move is valid only if the result is a network of the same tier on the same labels. Parallel arcs cannot be merged to make the result valid.

## Depends on

- Subdivision replaces an arc $(a,b)$ by $(a,w),(w,b)$. Suppression removes a vertex with one incoming and one outgoing arc, replacing the two arcs by one from its parent to its child.
- Indegree and outdegree count incoming and outgoing arcs respectively. Simplicity excludes loops and parallel arcs.

## Proof depends on

- This fixes a convention and needs no proof.

## Expansion

Check the root degree, order of subdivision and suppression, and treatment of moves returning an isomorphic network against the source.

## Sources

- Remie Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic network space*, DOI 10.7155/jgaa.00559, for the endpoint moves. The convention here specifies the intermediate operations explicitly.
