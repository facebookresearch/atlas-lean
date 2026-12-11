# The window energies are Zuker minimum free energies

With the block table
`zukerBlock` (unpaired bases and Zuker's closed structures), the band algorithm returns, for
windows of length `L` with `0 < L` and every window start `i` with `i + L ≤ |s|`, the Zuker
minimum free energy of the window `(s.drop i).take L` under `shiftEnergy E i`, the energies of
`E` read from position `i` on.
