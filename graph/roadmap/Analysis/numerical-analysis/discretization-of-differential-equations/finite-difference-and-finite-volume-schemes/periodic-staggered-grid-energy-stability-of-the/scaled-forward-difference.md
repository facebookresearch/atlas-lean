# Scaled Forward Difference

On the periodic grid $j \in \{0, \dots, N - 1\}$ with $j^+ = (j + 1) \bmod N$, write $(D_+ w)_j = (w_{j^+} - w_j)/h$, with real division by zero equal to $0$. For real $h, c, \Delta t$ and a real grid function $v$, the scaled forward difference is $A v = c\,\Delta t\, D_+ v$; in particular $A v = 0$ when $h = 0$.
