# Face successor of a dart

For a dart $d$ of a plane instance, let $d'$ be the dart of the
same edge seen from the other side ($d + 1$ for even $d$ and $d - 1$ for odd $d$), let $v$ be the
tail of $d'$, and let $k$ be the successor of edge $\lfloor d' / 2 \rfloor$ in the rotation at $v$.
The face successor of $d$ is $2k$ when the first endpoint of edge $k$ is $v$, and $2k + 1$
otherwise.

## Sources

- J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5.
