# ReLU network for iterated tent maps

At even layer indices the network maps $x$ to
$(\mathrm{relu}(x), \mathrm{relu}(x - 1/2))$; at odd layer indices it maps $(y_0, y_1)$ to
$\mathrm{relu}(2y_0 - 4y_1)$.
