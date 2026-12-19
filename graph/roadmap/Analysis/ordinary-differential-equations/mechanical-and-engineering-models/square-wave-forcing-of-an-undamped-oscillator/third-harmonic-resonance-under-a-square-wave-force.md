# Third-harmonic resonance under a square-wave force

Let $F : \mathbb{R}\to\mathbb{R}$ have period $2$, with $F(t)=-1$ on $(-1,0)$ and $F(t)=1$ on $(0,1)$. Away from the integer switching times, its sine series converges in increasing harmonic order:

$$
F(t)=\sum_{\substack{n\ge1,\ n\ \mathrm{odd}}}\frac{4\sin(n\pi t)}{\pi n}.
$$

For the undamped oscillator

$$
2x''(t)+18\pi^2x(t)=F(t),
$$

one particular displacement is

$$
x_p(t)=-\frac{t\cos(3\pi t)}{9\pi^2}
+\sum_{\substack{n\ge1,\ n\ \mathrm{odd}\\ n\ne3}}
\frac{2\sin(n\pi t)}{\pi^3 n(9-n^2)}.
$$

The natural angular frequency is $\sqrt{18\pi^2/2}=3\pi$. The third sine harmonic of the force has response $s(t)=-t\cos(3\pi t)/(9\pi^2)$, which satisfies

$$
2s''(t)+18\pi^2s(t)=\frac{4\sin(3\pi t)}{3\pi}
$$

for every real $t$. All the other odd harmonics contribute to the periodic series, which converges in increasing harmonic order for every real $t$ and has period $2$. With no initial values prescribed, the complementary terms $A\cos(3\pi t)+B\sin(3\pi t)$ may be added, where $A,B$ are arbitrary real constants. At every non-integer $t$, each resulting displacement is twice differentiable and satisfies the equation.

## Remarks

The source's claims beyond the statement above. The third sine harmonic of the force therefore produces the time-multiplied cosine rather than another periodic sine term (Lebl, 2026, v6.12, Example 4.5.2, p. 230).

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.5.2, Example 4.5.2, p. 229](https://www.jirka.org/diffyqs/diffyqs.pdf#page=229) (equation (4.10) and the driving series), [p. 230](https://www.jirka.org/diffyqs/diffyqs.pdf#page=230) (complementary solution and coefficient calculation), [p. 231](https://www.jirka.org/diffyqs/diffyqs.pdf#page=231) (particular solution). Exercise 4.5.1 asks to verify the **input** series; the resonant and nonresonant response coefficients are worked in the text. Lebl obtains the response by matching modes.
