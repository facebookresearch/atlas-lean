# Hamilton quaternions

For a type $R$ with $0$, $1$ and negation, the quaternions `Quaternion R`
are the quaternion-algebra type on $R$ with parameters $(-1,0,-1)$.
The underlying data are the four coordinates of $a+bi+cj+dk$.
Over a commutative ring, this parameter convention gives
$i^2=j^2=-1$ and $ij=k=-ji$; in particular $R=\mathbb R$ gives the
Hamilton algebra with its usual real coordinates.

## Sources

- The mathlib Community, [Quaternion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L674-L689).
