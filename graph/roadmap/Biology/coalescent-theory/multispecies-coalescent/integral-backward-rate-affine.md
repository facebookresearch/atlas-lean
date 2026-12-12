# Integral backward Rate affine

On the closed segment between `u` and `v`, suppose the reversed forward fraction and
sizes are `a+b*x`, `c+d*x`, `p+q*x`, with `q ≠ 0` and positive denominator. Then the
integrated backward rate is `F(v)-F(u)`, where `B=b*d/q`, `A=(a*d+b*c-p*B)/q`, `C=a*c-p*A`
and `F(x)=A*x+B*x²/2+(C/q)*log(p+q*x)`. The integral uses the orientation `u..v`.
