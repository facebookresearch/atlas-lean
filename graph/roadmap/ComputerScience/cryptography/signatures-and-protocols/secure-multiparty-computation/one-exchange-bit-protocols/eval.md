# Output law of a finite-register program

At security parameter $k$ and auxiliary bit
string $z$, a program maps each input $a$ to a probability distribution on its outputs: a table
gives its value at $a$; a coin gives a fair bit; a sequential composition runs its second part on
the output of its first, with fresh randomness; keeping the input pairs $a$ with the output;
iterating $q(k)$ times runs the body that often, each time with fresh randomness; a scan of $q(k)$
cells reads the first $q(k)$ cells of $z$; and an embedded closed program runs on the empty
string.

## Sources

- Derived here.
