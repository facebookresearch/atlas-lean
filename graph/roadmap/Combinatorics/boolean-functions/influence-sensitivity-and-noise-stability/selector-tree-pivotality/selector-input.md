# Input layout of a complete read-once selector tree

At height one the input is a bit. Each extra level supplies a fresh routing bit and two
independent copies of the previous input layout. The parameter $d$ counts levels above
the bottom bits, so the total height is $d+1$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercises 3.24–3.25, p. 87, concern read-once trees and ask about their sizes and influence. The recursive bit layout and height convention are defined here.
