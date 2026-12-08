# Normalization of a pointer-initialized allocation

Normalization of the allocation
$x = \mathrm{alloc}\ y$ at site `i`, whose initial content is the pointer value of the variable `y`:
the two operations $[\mathrm{alloc}\ x\ i\ \mathrm{none}, \mathrm{store}\ x\ y]$, that is,
$x = \mathrm{alloc}\ \mathrm{null}$ at site `i` followed by ${*}x = y$.
