# Population

The empty-start population of the Guiol–Machado–Schinazi (GMS) model after `n` steps, driven by
the noise sample `u`. Step `n` is a birth exactly when `u (n, 0) < p`, and then adds species `n`
with fitness `u (n, 1)`; otherwise it is a death, which removes the least fit living species and
leaves an empty population empty. Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16
(2011), Section 1) define this model for `p > 1/2`, starting with no species.
