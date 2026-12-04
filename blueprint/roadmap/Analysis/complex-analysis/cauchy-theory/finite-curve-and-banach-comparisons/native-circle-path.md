# A circle as a closed native path

For c in C and r in R, the closed path circlePath(c,r) has endpoints c+r and is given on 0<=t<=1 by c+r exp(2 pi i t). The definition allows r=0 and negative r.

## Sources

- Atlas-Lean at verified public1abb6734598255679064c292ddbf4e62ae6571ae — [source edition](https://github.com/facebookresearch/atlas-lean/blob/1abb6734598255679064c292ddbf4e62ae6571ae/MathlibExt/Analysis/Complex/WindingNumber.lean), public exposed circlePath constructor and complete endpoint/continuity proof, lines525–529.
