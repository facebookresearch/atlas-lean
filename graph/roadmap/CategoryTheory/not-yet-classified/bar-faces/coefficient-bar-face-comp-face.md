# Coefficient Bar Face comp face

For `i,j : Fin (n + 2)` with `i ≤ j`, the two face composites
from degree `n + 2` to degree `n` agree:
`coefficientBarFace M j.succ ≫ coefficientBarFace M i =
coefficientBarFace M i.castSucc ≫ coefficientBarFace M j`.
