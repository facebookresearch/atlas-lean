# External balance of a countercurrent cascade

In a finite chain of $N \in \mathbb{N}$ stages with real carrier flows (for $N = 0$ there are no stage equations and the two boundary expressions coincide identically), where the liquid passes from stage $n - 1$ to stage
$n$ and the vapour from stage $n + 1$ to stage $n$, the steady component balances of the stages,
$L_{n-1} x_{n-1} + V_{n+1} y_{n+1} = L_n x_n + V_n y_n$, add up to the balance of the two entering and two leaving streams,
$L_0 x_0 + V_{N+1} y_{N+1} = L_N x_N + V_1 y_1$, because every interstage stream enters one balance and leaves another. No
equilibrium relation is used.

Equivalently, the net flow $L_k x_k - V_{k+1} y_{k+1}$ has the same value on either side of each
stage $k+1$, so its values at the two ends agree.

## Sources

- Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*, LibreTexts, [Section 1.4, Equation 9.1](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.04%3A_Absorption_and_Stripping), gives the absorber operating line for constant solute-free carrier rates. Subtracting that line at adjacent cuts gives the constant-carrier special case of the stage balance assumed above.

The physical cascade in the source assumes $N \ge 1$ and positive carrier flows; the telescoping identity for $N = 0$ and arbitrary real carrier flows is derived here.
