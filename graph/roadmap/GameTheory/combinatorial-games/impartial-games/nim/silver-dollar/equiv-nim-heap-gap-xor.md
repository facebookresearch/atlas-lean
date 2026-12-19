# Silver Dollar has the nim-value of its paired gaps

For any strictly decreasing list
of occupied natural cells on a single strip, with no distinguished coin, one legal move slides
one coin left without passing or landing on another. Under last-move-wins play the game is
equivalent to a Nim heap of size `gapXor p`: xor the intervening empty-cell counts in pairs
formed from the right and include the origin gap of an unpaired coin. Equivalence here means
that adding any impartial game gives the same winning status in both sums. For a pair $a>b$ the
gap is $\max(a-b-1,0)$, where the maximum expresses natural-number subtraction.

## Sources

- Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1), 23 February 2017, §1.3, p. 5, the unnumbered display for ordinary Silver Dollar, citing *Winning Ways*, Chapter 11. The equivalence for the explicit slide game is proved here.
