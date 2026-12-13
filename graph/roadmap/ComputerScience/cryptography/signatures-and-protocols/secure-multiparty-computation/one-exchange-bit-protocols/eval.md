# Output law of a finite-register program

For a natural security parameter $k$, a finite auxiliary bit string $z$ and an input $a$,
a program gives a probability distribution on outputs. A table returns its value at $a$;
a coin returns a fair bit. Sequencing samples the first output and runs the second program on it;
keeping the input pairs $a$ with the sampled output. A loop with count polynomial $q$ starts
at $a$ and runs its body $q(k)$ times, sampling at each step. A scan with count polynomial $q$
returns the state after $q(k)$ updates from $a$ along $z$, using end markers after the last bit.
An embedded closed program runs on $a$ with empty auxiliary string.
