# Head-star decomposition with independent heaps

For a valid finite star position $p$
with one or more ordinary coins on every arm and only cell zero shared, there is a unique $h$
such that the normal-play head star (one innermost coin on odd arms, two on even arms) is
equivalent to a Nim heap of size $h$ and the full position to the heap of size $h$ xor `tailXor p`.
Each successive outer pair $x\lt y$ contributes $\max(y-x-1,0)$, its empty-cell count. Equivalence
means the same outcome after addition of any impartial game; it is not a bijection of moves.

## Sources

- Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1), 23 February 2017, §2, Definition 1 and Theorem 2, pp. 6–9: the head-star formula on p. 7 and its Nim-heap formulation on p. 8. The shared-origin coordinate version is proved here.
