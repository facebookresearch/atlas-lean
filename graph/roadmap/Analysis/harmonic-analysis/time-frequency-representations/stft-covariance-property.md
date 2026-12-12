# Time-frequency covariance of the Short-Time Fourier Transform

Applying a time-frequency shift $\pi(u, \eta) = M_\eta T_u$ to a signal $f \in L^2(\mathbb{R}^d)$ shifts its Short-Time Fourier Transform in phase space by $(u, \eta)$ up to an explicit unimodular phase factor, leaving the spectrogram strictly shift-covariant.

Let $f, g \in L^2(\mathbb{R}^d)$ and let $(u, \eta), (x, \omega) \in \mathbb{R}^d \times \mathbb{R}^d$. Then

$$
V_g\bigl(M_\eta T_u f\bigr)(x, \omega) = e^{-2\pi i \langle u, \omega - \eta \rangle} V_g f(x - u, \omega - \eta).
$$

Equivalently, shifting the window produces $V_{M_\eta T_u g} f(x, \omega) = e^{2\pi i \langle x, \eta \rangle} V_g f(x + u, \omega + \eta)$. In particular, the STFT magnitude and spectrogram are strictly covariant under all time-frequency shifts:

$$
\bigl|V_g\bigl(M_\eta T_u f\bigr)(x, \omega)\bigr| = |V_g f(x - u, \omega - \eta)|.
$$

The proof expands $\langle M_\eta T_u f, M_\omega T_x g \rangle = \langle f, T_{-u} M_{\omega - \eta} T_x g \rangle$ and applies the Heisenberg commutation relation $T_{-u} M_{\omega - \eta} = e^{2\pi i \langle u, \omega - \eta \rangle} M_{\omega - \eta} T_{-u}$, with the conjugate-linearity in the second slot producing the factor $e^{-2\pi i \langle u, \omega - \eta \rangle}$.

## Depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)

## Proof depends on

- [Short-Time Fourier Transform](short-time-fourier-transform.md)
- [Heisenberg commutation relations and Fourier intertwining](heisenberg-commutation-relations.md)

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.1, Lemma 3.1.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
