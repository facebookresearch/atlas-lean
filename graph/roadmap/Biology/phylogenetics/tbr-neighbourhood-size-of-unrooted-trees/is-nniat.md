# Is NNIAt

Let $T$ and $U$ be unrooted binary trees on the same $n$ leaf labels. Let $A$ be a
subset of the labels and $A^c$ its complement. A nearest-neighbour interchange (NNI)
from $T$ to $U$ at the split $A \mid A^c$ means that both of the following hold:

* The move is a subtree prune and regraft (SPR) at this split. Both trees display the
  split but are not isomorphic by a label-preserving map. They display the same quartets
  on each side, and on at least one side they still agree after adjoining any one label
  from the opposite side. Agreement tests every four distinct labels in the set and is
  automatic for fewer than four.
* There exist an internal edge $uv$ of $T$, a neighbour $b \ne v$ of $u$ and a neighbour
  $c \ne u$ of $v$ such that the labels on the $b$ side of $ub$ are either $A$ or $A^c$.
  Replacing $ub$ and $vc$ by $uc$ and $vb$ must give a tree isomorphic to $U$ by a map
  preserving every leaf label.
