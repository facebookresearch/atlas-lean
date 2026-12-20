# Flipping one addressed bit in a complete selector tree

A list of branch bits addresses one node from the root, taking left for false. Flip its
bit, leaving every other node unchanged; if the address is deeper than the tree, do nothing.
The tree has $d+1$ bit levels and the empty list addresses its root.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.25, p. 87, asks for total influence of the specified read-once tree. The node-addressed flip operation, including its out-of-range case, is defined here.
