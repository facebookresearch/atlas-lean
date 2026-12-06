# Joint CDF

For a jointly measurable process $X$ under a probability measure and at $t\ge0$, this is the
joint probability of endpoint state $k$ and a closed lower orthant for the path integral:

$$
F_k(t,x)=\mu\{\omega:X(t_+,\omega)=k,\ L(t,\omega)\le x\},
$$

where the comparison is coordinatewise and $t_+=\max(t,0)$. For $t<0$ this tests the initial
state and compares $t\,v(X(0,\omega))$ with $x$, not zero with $x$. For a general measure the
definition uses the real-valued mass `μ.real` of the same set.
