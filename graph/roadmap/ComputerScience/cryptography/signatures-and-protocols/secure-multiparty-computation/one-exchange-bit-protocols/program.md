# Uniform finite-register programs

An open or closed program with given input and output types is built from the following
instructions: a table between finite sets; a coin with no input and one bit of output; two
programs run in sequence; a program that returns its input alongside its result; or a loop
that repeats a program on one state type $q(k)$ times. Here $k$ is a natural security parameter
and $q$ is a fixed polynomial with natural coefficients. An open program can also scan $q(k)$
cells of an auxiliary bit string, updating a finite state with a bit or an end marker, or run a
closed program. The syntax does not depend on $k$.
