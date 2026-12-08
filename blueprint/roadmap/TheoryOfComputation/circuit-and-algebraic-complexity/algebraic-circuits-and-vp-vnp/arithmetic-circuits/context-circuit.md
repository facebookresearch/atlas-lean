# Circuit of a program after $n$ steps

The circuit with inputs
$A \oplus \{0, \dots, n - 1\}$ that reads the results of the $n$ earlier steps as inputs: for a
program that names outputs it has no gates and those outputs; for a program that starts with a
gate it is the circuit of the rest with the one-step circuit of that gate substituted for its
inputs.
