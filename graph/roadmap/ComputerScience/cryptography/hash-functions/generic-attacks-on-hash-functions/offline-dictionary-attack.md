# Offline dictionary attack against hashed passwords

Let $H$ be a hash function (given as an [oracle](../../security-games/oracle-algorithms/oracle-comp.md)) and $D = [w_1, \dots, w_n]$ a dictionary of candidate passwords, a list of passwords. Given a hash value $v$, the *offline dictionary attack* queries $H$ at $w_1, w_2, \dots$ in this order and stops at the first $w_i$ with $H(w_i) = v$, returning it, or returns nothing after querying $H$ at every word of $D$ when there is none. Then:

- for every $H$ and $v$ the attack returns the first word $w$ of $D$ with $H(w) = v$, or nothing when there is none, and it queries $H$ at the words of $D$ in order, up to and including that word, or at all of $D$ when there is none;
- for every $v$ the attack makes at most $|D|$ oracle queries along every path, whatever the answers, so it evaluates $H$ at most $|D|$ times;
- for every $H$ and every password $\mathrm{pw}$ in $D$, given $v = H(\mathrm{pw})$ the attack returns a password with the same hash as $\mathrm{pw}$ (possibly $\mathrm{pw}$ itself);
- for every distribution $\mu$ on passwords and every $H$, if the password $\mathrm{pw}$ is drawn from $\mu$, the attack given $H(\mathrm{pw})$ returns a password with the same hash as $\mathrm{pw}$ with probability at least $\mu(D)$, the probability that $\mathrm{pw}$ is a word of $D$.

## Expansion

The true password is in $D$, so the search stops at or before it.

## Sources

- A. J. Menezes, P. C. van Oorschot and S. A. Vanstone, "Handbook of Applied Cryptography", CRC Press, 1996, §10.2.2(ii)–(iii).
