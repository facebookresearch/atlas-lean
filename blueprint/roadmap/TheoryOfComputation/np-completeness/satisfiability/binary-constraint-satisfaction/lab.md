# Labels of the BINARY CSP emitter

The control labels are: $\mathrm{rdN}$ (reading the
number of vertices); $\mathrm{ed}$ (the start of an edge, or the end of the input); $\mathrm{rdU}$
and $\mathrm{rdV}$ (reading the endpoints of an edge); $\mathrm{cmp}$ and, for every ordering
$o$, the labels $\mathrm{rc}(o)$ and $\mathrm{rcB}(o)$ (comparing the endpoints); $\mathrm{rel}(e)$
for each bit $e$ (writing the relation bits); $\mathrm{mvV}$, $\mathrm{mvU}$ and, for every label
$l$ of the unary-to-binary conversion, its copies $\mathrm{binV}(l)$ and $\mathrm{binU}(l)$
(writing the endpoints in binary); $\mathrm{frm}$ (moving the frame of a constraint onto the
accumulator); $\mathrm{fin}$, $\mathrm{fz}$ and $\mathrm{fD}$ (writing the output);
$\mathrm{bad}$, which writes the encoding of the infeasible instance; and the halting label
$\mathrm{done}$.
