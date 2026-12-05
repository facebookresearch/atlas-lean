# The second-order Dyson coefficient between occupation kets

The time triangle specifies which perturbation acts first. With a coupling used only to count powers, the first two corrections can be determined from scalar integrals without claiming the resulting series converges.

**Theorem.** Take the [interaction-picture entries](interaction-picture-entries.md) $(W_I(s))_{rn}=\langle r|W_I(s)|n\rangle$ on the finite-particle domain. Fix $t_0\in\mathbb R$ and let $t\ge t_0$. Write $U^{[2]}(t)=I+gC_1(t)+g^2C_2(t)$, with $g$ a central formal indeterminate. The coefficient equations $i\partial_t U^{[2]}=gW_I(t)U^{[2]}\pmod{g^3}$, $U^{[2]}(t_0)=I$, have unique coefficients among endomorphisms of the domain with differentiable matrix entries (right derivative at $t_0$). For any input and output occupations $n,r$, these entries are

$$
(C_1(t))_{rn}=-i\int_{t_0}^{t} (W_I(s))_{rn}\,ds,\qquad
(C_2(t))_{rn}=-\sum_h\int_{t_0}^{t}ds\int_{t_0}^{s}du\;(W_I(s))_{rh}(W_I(u))_{hn}.
$$

Here $h$ ranges over the finite support of the column $W|n\rangle$. For that input the possible outputs of $C_2$ lie in the union of the supports of $W|h\rangle$ for these $h$. Integrals are ordinary complex-valued integrals; the formula is not a norm estimate for a nonzero numerical coupling.

## Proof by matching powers

The coefficients of $g$ and $g^2$ give $iC'_1=W_I$ and $iC'_2=W_IC_1$, both with zero initial data. Integrate the first equation and substitute it into the second. The inner time $u$ acts on the input first; the later $s$ acts on the intermediate ket. Each entry is a finite sum of continuous phases, so the fundamental theorem of calculus verifies the formulas. For uniqueness, two first-order coefficients have entrywise difference with zero derivative and zero initial value. Apply the real mean value theorem to its real and imaginary parts on $[t_0,t]$ for $t>t_0$; the right derivative at $t_0$ ensures continuity there. The first coefficients agree, so the second coefficients have the same zero-difference argument. At $t=t_0$ use the initial values. No infinite sum over interaction orders is used.

## A check that detects reversed time order

Retain a single zero-momentum mode of positive frequency $\omega=m$ and set $W=a+a^\dagger$. For input and output vacuum only the intermediate one-quantum ket contributes. The ordered product has vacuum entry $e^{-i\omega(s-u)}$. For $T=t-t_0=\pi/\omega$ its contribution is

$$
(C_2(t))_{00}=-\int_0^T (T-v)e^{-i\omega v}\,dv=\frac{-2+i\pi}{\omega^2}.
$$

Reversing the operators conjugates the result and changes its imaginary part. In contrast, a number-operator perturbation is diagonal and constant in this picture: on the occupation $n$ its quadratic coefficient is $-(t-t_0)^2 n_q^2/2$ for $W=N_q$. That case checks the area of the triangle, but cannot test the order of the operators.

## Depends on

- [A free real scalar field with a finite mode cutoff](../finite-mode-scalar-field.md)
- [Interaction-picture matrix elements](interaction-picture-entries.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Interaction-picture matrix elements](interaction-picture-entries.md)

## Sources

- OpenStax, *Calculus*, vol. 1, [§4.4, the Mean Value Theorem](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem) and [§5.3, the Fundamental Theorem of Calculus, Part 1](https://openstax.org/books/calculus-volume-1/pages/5-3-the-fundamental-theorem-of-calculus), applied to the real and imaginary parts of the scalar entries.
- David Tong, *Quantum Field Theory*, [§3.1.1, Eqs. (3.216)–(3.217) and (3.221)–(3.224)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html#SS1.SSS1), for the initial condition, evolution equation and the ordered second-order term. The two checks evaluate those coefficients in the stated oscillator examples.
