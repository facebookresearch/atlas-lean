# Catalan numbers by convolution

The Catalan numbers form the sequence of natural numbers defined by $C_0=1$ and $C_{n+1}=\sum_{i=0}^n C_iC_{n-i}$ for each natural number $n$.

## Idea

Split an ordered binary tree at its root. If its left subtree uses $i$ nodes, the remaining nodes go on the right; swapping the subtrees need not give the same tree. This is why the recurrence counts ordered pairs.

## Statements

- [The Catalan numbers by convolution](the-catalan-numbers-by-convolution.md) (`catalan`)

## In Mathlib

- [`BinaryTree.treesOfNumNodesEq_card_eq_catalan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Catalan/Tree.lean#L73 "BinaryTree.treesOfNumNodesEq_card_eq_catalan") — Counting binary trees with a prescribed number of nodes.
